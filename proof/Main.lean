import Lean.Data.Json
import ErrLogReturn

/-!
The model as a program, for the differential tests in the Go packages. Each line on
stdin is a JSON object naming a function and its arguments. Each line on stdout is that
function's result, as JSON.

`sys` takes the `funcs` of a system of helpers, each a `prog`, the names of its `inputs`, and the
callees it `asks` for in the order the analyzer meets them. It answers, for each input of each, what
the analyzer's summary says it logs (`Sys.analyzeAll`, which the analyzer's order of summarizing
decides) and what each rejected rule would say. `reversed` is the summary when the helpers are met
in the other order, and `optFix` says that the assumed summary `opt` is one that the rule accepts.
`flows` says, for each input, whether it may reach the result (`Sys.flowsAll`), and what two other
rules would say; `flowsFix` says that `flowsAll` is closed under the rule, which `flowsAll_sound`
needs, and `carriesSound` that no log reads a call result that the must rule counts (#62).

`walk` takes a `prog` and answers what the analyzer should report on it, which log calls
have a run that logs and returns one value, which the rejected φ-expanding rule would
report, which the rejected rule that matches SSA values alone (`naive`) would, and which the
rejected rule that takes every exit of a loop (`noExits`) would, when its walks are within the
budget. `dropped` lists the log calls
whose walk leaves out an exit of a loop.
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
  match j.getObjVal? "call", j.getObjVal? "log", j.getObjVal? "callSelf", j.getObjVal? "callFn" with
  | .ok c, _, _, _ => do return .call (← Lean.fromJson? c)
  | _, .ok l, _, _ => do return .log (← Lean.fromJson? l)
  | _, _, .ok r, _ => do return .callSelf (← Lean.fromJson? r)
  | _, _, _, .ok f => do
    let dst ← match f.getObjVal? "dst" with
      | .ok d => some <$> Lean.fromJson? d
      | .error _ => pure none
    return .callFn (← f.getObjValAs? Nat "g") (← f.getObjValAs? (List Nat) "args") dst
  | _, _, _, _ =>
    throw "an instruction is {call: v}, {log: v}, {callSelf: v} or {callFn: {g, args, dst?}}"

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

def parseOp (s : String) : Except String CmpOp :=
  match s with
  | "eq" => pure .eq
  | "ne" => pure .ne
  | "lt" => pure .lt
  | "le" => pure .le
  | "gt" => pure .gt
  | "ge" => pure .ge
  | _ => throw s!"unknown comparison {s}"

/-- A condition is absent (opaque), `{hard: x}`, `{cmp: [x, op, k]}`, or `{nil: [x, yesIsNil]}`. -/
def parseCond (j : Json) : Except String Cond :=
  match j.getObjVal? "cond" with
  | .error _ => pure .opaque
  | .ok c =>
    if c.isNull then pure .opaque
    else
      match c.getObjVal? "hard", c.getObjVal? "cmp", c.getObjVal? "nil" with
      | .ok x, _, _ => do return .hard (← Lean.fromJson? x)
      | _, .ok a, _ => do
        match ← (Lean.fromJson? a : Except String (List Json)) with
        | [x, op, k] =>
          let x ← Lean.fromJson? x
          let op ← parseOp (← Lean.fromJson? op)
          let k ← Lean.fromJson? k
          return Cond.cmp x op k
        | _ => throw "a cmp is [counter, op, constant]"
      | _, _, .ok a => do
        match ← (Lean.fromJson? a : Except String (List Json)) with
        | [x, yes] => return Cond.nilTest (← Lean.fromJson? x) (← Lean.fromJson? yes)
        | _ => throw "a nil test is [error, yesIsNil]"
      | _, _, _ => throw "a condition is {hard: x}, {cmp: [x, op, k]} or {nil: [x, yesIsNil]}"

/-- A counter edge is `[pred, "const", k]` or `[pred, "add", d]`. -/
def parseCounter (j : Json) : Except String Counter := do
  let edges ← (← j.getObjValAs? (List (List Json)) "edges").mapM fun e =>
    match e with
    | [p, kind, v] => do
      let p ← Lean.fromJson? p
      let v ← Lean.fromJson? v
      match ← (Lean.fromJson? kind : Except String String) with
      | "const" => pure (p, NumOp.const v)
      | "add" => pure (p, NumOp.add v)
      | "free" => pure (p, NumOp.free)
      | other => throw s!"unknown counter operand {other}"
    | _ => throw "a counter edge is [predecessor, kind, constant]"
  return { dst := ← j.getObjValAs? Nat "dst", edges }

def parseBlock (j : Json) : Except String Block := do
  let counters ←
    match j.getObjVal? "counters" with
    | .error _ => pure []
    | .ok cs => do (← Lean.fromJson? cs : List Json).mapM parseCounter
  return {
    phis := ← (← j.getObjValAs? (List Json) "phis").mapM parsePhi
    body := ← (← j.getObjValAs? (List Json) "body").mapM parseInstr
    term := ← parseTerm (← j.getObjVal? "term")
    cond := ← parseCond j
    counters }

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
      ("naive", toJson ((P.reportsWith false true).map (siteJson ·.site))),
      ("noExits", toJson (if P.withinBudgetAll checkMaxSteps then
        (P.reportsWith true false).map (siteJson ·.site) else [])),
      ("dropped", toJson ((P.sites.filter fun (b, _, _) => !(P.exits b).isEmpty).map
        fun (b, i, _) => siteJson (b, i)))]

def parseFn (j : Json) : Except String Fn := do
  return {
    prog := ← parseProg (← j.getObjVal? "prog")
    inputs := ← j.getObjValAs? (List Nat) "inputs"
    asks := ← j.getObjValAs? (List Nat) "asks" }

/-- The summaries of a system of helpers: what `summaryLogs` says of each input, and what each
rejected rule would say. `must` is the analyzer's rule, which the Go test holds to the analyzer, and
the others name the programs that the floors count. -/
def sys (j : Json) : Except String Json := do
  let S : Sys ← (← j.getObjValAs? (List Json) "funcs").mapM parseFn
  match S.zipIdx.findSome? fun (fn, i) => (fn.wfError S).map fun why => (i, why) with
  | some (i, why) =>
    return Json.mkObj [("wellFormed", toJson false), ("why", toJson s!"function {i}: {why}")]
  | none =>
    let view := S.analyzeAll.logs
    let reversed := (S.analyze (List.range S.length).reverse).logs
    let opt := S.opt
    let inputs := fun g => List.range ((S[g]?.map (·.inputs.length)).getD 0)
    return Json.mkObj [
      ("wellFormed", toJson true),
      ("optFix", toJson S.optFixB),
      ("flowsFix", toJson S.flowsFixB),
      ("carriesSound", toJson S.carriesSoundB),
      ("funcs", toJson ((List.range S.length).map fun g =>
        Json.mkObj [
        ("flows", toJson ((inputs g).map fun k =>
          Json.mkObj [
            ("may", toJson (S.flowsAll g k)),
            ("mustMerge", toJson (S.mustFlows S.flowsAll g k)),
            ("noCalls", toJson (S.G (fun _ _ => false) g k))])),
        ("logs", toJson ((inputs g).map fun k =>
          Json.mkObj [
            ("must", toJson (view g k)),
            ("noNil", toJson (S.noNilLogs view g k)),
            ("nonNil", toJson (S.nonNilLogs view g k)),
            ("may", toJson (S.mayLogs view g k)),
            ("mergeAny", toJson (S.mergeAnyLogs view g k)),
            ("opt", toJson (opt g k)),
            ("reversed", toJson (reversed g k)),
            ("noCalls", toJson (S.F (fun _ _ => false) g k)),
            ("wrongArg", toJson (S.F (fun h _ => view h 0) g k)),
            ("noResult", toJson (S.noResultLogs view g k))]))]))]

def handle (line : String) : Json :=
  match (do
    let j ← Json.parse line
    match ← j.getObjValAs? String "fn" with
    | "walk" => walk j
    | "sys" => sys j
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
