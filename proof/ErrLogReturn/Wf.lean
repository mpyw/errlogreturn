import ErrLogReturn.Model

/-!
# Well-formedness

A program the model covers is a function body that `buildssa` could have built. The
checks below decide that, so a generator can test each program it makes, and
`wfB_sound` proves what each theorem may assume of a program that passes.
-/

namespace ErrLogReturn

/-- A log call reads a value a call or a φ-node of an earlier point made: no log
precedes the call that defines its argument in the same block. -/
def Block.orderOk (b : Block) : Bool :=
  go b.body
where
  go : List Instr → Bool
    | [] => true
    | .log a :: rest => !(rest.filterMap Instr.callDst).contains a && go rest
    | .call _ :: rest => go rest

/-- Every use of the latest block of a run is defined by then: the φ-nodes took an
operand, and the log calls and the return read a value that holds an error. -/
def Prog.usesAt (P : Prog) (τ : List BlockId) : Bool :=
  match τ with
  | [] => true
  | q :: _ =>
    match P.block? q with
    | none => false
    | some blk =>
      blk.phis.all (fun φ => (P.val τ φ.dst).isSome)
      && blk.body.all (fun i => match i with
          | .log a => (P.val τ a).isSome
          | .call _ => true)
      && (match blk.term with
          | .ret (some w) => (P.val τ w).isSome
          | _ => true)

def Prog.checkForward (P : Prog) : Bool :=
  (List.range P.n).all fun p => (P.succs p).all fun t => decide (p < t) && decide (t < P.n)

def Prog.checkReach (P : Prog) : Bool :=
  (List.range P.n).all fun t => t == 0 || !(P.preds t).isEmpty

def Prog.checkBranch (P : Prog) : Bool :=
  P.blocks.all fun blk => match blk.term with
    | .branch y n => y != n
    | _ => true

def Prog.checkEntry (P : Prog) : Bool :=
  match P.block? 0 with
  | some blk => blk.phis.isEmpty
  | none => false

/-- A φ-node has one operand for each predecessor, and no other. -/
def Prog.checkPhis (P : Prog) : Bool :=
  (List.range P.n).all fun t =>
    match P.block? t with
    | none => false
    | some blk => blk.phis.all fun φ =>
        let keys := φ.edges.map (·.1)
        decide keys.Nodup
        && keys.all (fun k => (P.preds t).contains k)
        && (P.preds t).all (fun p => (φ.edge p).isSome)

def Prog.checkOrder (P : Prog) : Bool := P.blocks.all Block.orderOk

/-- No value is defined twice: not by two blocks, and not by a φ-node and a call of
one block. -/
def Prog.checkUnique (P : Prog) : Bool :=
  (List.range P.n).all fun q =>
    match P.block? q with
    | none => false
    | some blk =>
      blk.phis.all (fun φ => !blk.callDsts.contains φ.dst)
      && (List.range P.n).all fun q' =>
        q == q' ||
          match P.block? q' with
          | none => false
          | some blk' => blk.defs.all fun x => !blk'.defs.contains x

def Prog.checkUses (P : Prog) : Bool := P.trails.all P.usesAt

/-- The program is well-formed. -/
def Prog.wfB (P : Prog) : Bool :=
  P.n != 0 && P.checkForward && P.checkReach && P.checkBranch && P.checkEntry
    && P.checkPhis && P.checkUnique && P.checkOrder && P.checkUses

/-- The first check a program fails, in words, for a generator to print. -/
def Prog.wfError (P : Prog) : Option String :=
  if P.n == 0 then some "the program has no block"
  else if !P.checkForward then some "an edge doesn't go to a later block"
  else if !P.checkReach then some "a block after the entry has no predecessor"
  else if !P.checkBranch then some "a branch takes one block twice"
  else if !P.checkEntry then some "the entry block has a φ-node"
  else if !P.checkPhis then some "a φ-node doesn't have one operand per predecessor"
  else if !P.checkUnique then some "a value is defined twice"
  else if !P.checkOrder then some "a log call precedes the call that defines its argument"
  else if !P.checkUses then some "a use is not defined on some run"
  else none

/-- What the theorems may assume of a program: what `wfB` decides, in the terms
the proofs read. -/
structure WF (P : Prog) : Prop where
  nonempty : 0 < P.n
  forward : ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n
  hasPred : ∀ t, 0 < t → t < P.n → ∃ p, t ∈ P.succs p
  /-- A value is defined by one block. -/
  unique : ∀ q q' blk blk' x, P.block? q = some blk → P.block? q' = some blk' →
    x ∈ blk.defs → x ∈ blk'.defs → q = q'
  /-- A block does not define a value by a φ-node and by a call. -/
  phiNotCall : ∀ q blk φ, P.block? q = some blk → φ ∈ blk.phis → φ.dst ∉ blk.callDsts
  /-- Every use is defined on every run. -/
  usesDefined : ∀ τ, Trail P τ → P.usesAt τ = true

end ErrLogReturn
