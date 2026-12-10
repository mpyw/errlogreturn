import Lean.Data.Json
import ErrLogReturn

/-!
The model as a program, for the differential tests in the Go packages. Each line on
stdin is a JSON object naming a function and its arguments. Each line on stdout is that
function's result, as JSON.

`walk` takes a `prog` and answers what the analyzer should report on it, which log calls
have a run that logs and returns one value, which the rejected φ-expanding rule would
report, and which the rejected rule that matches SSA values alone (`naive`) would.
`withinBudget` says no log call's walk enters more blocks than the analyzer's step budget
(`checkMaxSteps`) allows. The analyzer matches the model only there (`reportsWithin_eq`), so
past it the model does not walk. A `prog` that is not well-formed gets `wellFormed: false` and the
first check it fails; `scc` is set when that check is the one that no φ-node reads a φ-node
of a block on a cycle with its own, which `swap_unsound` shows the analyzer gets wrong.
-/

open Lean (Json ToJson toJson)
open ErrLogReturn

def parsePhi (j : Json) : Except String Phi := do
  let edges ← (← j.getObjValAs? (List (List Nat)) "edges").mapM fun e =>
    match e with
    | [p, v] => pure (p, v)
    | _ => throw "an edge is [predecessor, operand]"
  return { dst := ← j.getObjValAs? Nat "dst", edges }

def parseInstr (j : Json) : Except String Instr :=
  match j.getObjVal? "call", j.getObjVal? "log" with
  | .ok c, _ => do return .call (← Lean.fromJson? c)
  | _, .ok l => do return .log (← Lean.fromJson? l)
  | _, _ => throw "an instruction is {call: v} or {log: v}"

def parseTerm (j : Json) : Except String Term := do
  match j.getObjVal? "jump", j.getObjVal? "branch", j.getObjVal? "ret" with
  | .ok t, _, _ => return .jump (← Lean.fromJson? t)
  | _, .ok b, _ =>
    match ← (Lean.fromJson? b : Except String (List Nat)) with
    | [y, n] => return .branch y n
    | _ => throw "a branch is [yes, no]"
  | _, _, .ok r =>
    if r.isNull then return .ret none else return .ret (some (← Lean.fromJson? r))
  | _, _, _ => throw "a terminator is jump, branch or ret"

def parseBlock (j : Json) : Except String Block := do
  return {
    phis := ← (← j.getObjValAs? (List Json) "phis").mapM parsePhi
    body := ← (← j.getObjValAs? (List Json) "body").mapM parseInstr
    term := ← parseTerm (← j.getObjVal? "term") }

def parseProg (j : Json) : Except String Prog := do
  return { blocks := ← (← j.getObjValAs? (List Json) "blocks").mapM parseBlock }

def siteJson (s : BlockId × Nat) : Json := toJson [s.1, s.2]

/-- How many operands each φ-node on the chain has, for the values that were resolved. -/
def arities (P : Prog) (chain : List ValId) : List Nat :=
  (chain.dropLast).map fun x => ((P.phiAny x).map (·.edges.length)).getD 0

def reportJson (P : Prog) (r : Report) : Json :=
  let logged := r.logged
  Json.mkObj [
    ("site", siteJson r.site),
    ("logged", toJson r.logged),
    ("ret", toJson r.ret),
    ("steps", toJson r.steps.reverse),
    ("chain", toJson r.chain),
    ("arities", toJson (arities P r.chain)),
    ("loggedPhi", toJson (P.phiAny logged).isSome)]

def walk (j : Json) : Except String Json := do
  let P ← parseProg (← j.getObjVal? "prog")
  match P.wfError with
  | some why =>
    return Json.mkObj [
      ("wellFormed", toJson false), ("why", toJson why),
      ("scc", toJson (P.wfCore && !P.checkScc))]
  | none =>
    if !P.withinBudgetB checkMaxSteps then
      return Json.mkObj [("wellFormed", toJson true), ("withinBudget", toJson false)]
    return Json.mkObj [
      ("wellFormed", toJson true),
      ("withinBudget", toJson true),
      ("reports", toJson (P.reports.map (reportJson P))),
      ("genuine", toJson (P.genuine.map siteJson)),
      ("expand", toJson (P.expandReports.map siteJson)),
      ("naive", toJson ((P.reportsWith false).map (siteJson ·.site)))]

def handle (line : String) : Json :=
  match (do
    let j ← Json.parse line
    match ← j.getObjValAs? String "fn" with
    | "walk" => walk j
    | other => throw s!"unknown function {other}" : Except String Json) with
  | .ok r => r
  | .error e => Json.mkObj [("error", toJson e)]

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if !line.isEmpty then IO.println (handle line).compress
  loop h

def main : IO Unit := do
  loop (← IO.getStdin)
