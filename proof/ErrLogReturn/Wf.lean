import ErrLogReturn.Dom

/-!
# Well-formedness

A program the model covers is a function body that `buildssa` could have built. The
checks below decide that, so a generator can test each program it makes, and
`wfB_sound` proves what each theorem may assume of a program that passes.

A use is defined where its definition dominates it. That is what SSA says, and it is
decided by `domB`, a closure over the graph, since a graph with cycles has more runs than
a check can list.

The last check, `checkScc`, is not a rule of SSA. It rules out a φ-node that reads a
φ-node of a block on a common cycle with its own, as the φ-nodes of a loop that swap
variables do. The walk resolves a φ-node once, by the edge it entered the block on, so it
reads such an operand as of the later entry. `Phi.swap_unsound` is the program where that
reports an error that no run logs and returns.
-/

namespace ErrLogReturn

/-- A log call, or a call of a function, reads a value a call or a φ-node of an earlier point
made: none precedes the call that defines its argument in the same block, and a call does not read
its own result (`r := h(r)`). -/
def Block.orderOk (b : Block) : Bool :=
  go b.body
where
  go : List Instr → Bool
    | [] => true
    | .log a :: rest => !(rest.filterMap Instr.callDst).contains a && go rest
    | .callSelf a :: rest => !(rest.filterMap Instr.callDst).contains a && go rest
    | .callFn _ args dst :: rest =>
      args.all (fun a => dst != some a && !(rest.filterMap Instr.callDst).contains a) && go rest
    | .call _ :: rest => go rest

/-- The block that defines `x`. -/
def Prog.defBlock (P : Prog) (x : ValId) : Option BlockId :=
  (List.range P.n).find? fun q =>
    match P.block? q with
    | some blk => blk.defs.contains x
    | none => false

/-- `x` is defined by `t`, or by a block that dominates it. -/
def Prog.definedAt (P : Prog) (x : ValId) (t : BlockId) : Bool :=
  match P.defBlock x with
  | some q => P.domB q t
  | none => false

/-- Every use is defined where it is read: a φ-node operand at the end of the block it
comes from, a log call and a return at their block. -/
def Prog.checkUses (P : Prog) : Bool :=
  (List.range P.n).all fun t =>
    match P.block? t with
    | none => false
    | some blk =>
      blk.phis.all (fun φ => φ.edges.all fun e => P.definedAt e.2 e.1)
      && blk.body.all (fun i => match i with
          | .log a => P.definedAt a t
          | .callSelf a => P.definedAt a t
          | .callFn _ args _ => args.all fun a => P.definedAt a t
          | .call _ => true)
      && (match blk.term with
          | .ret (some w) => P.definedAt w t
          | _ => true)

/-- Every edge goes to a block that exists, and none to the entry. -/
def Prog.checkEdges (P : Prog) : Bool :=
  (List.range P.n).all fun p => (P.succs p).all fun t => decide (t < P.n) && t != 0

/-- Every block is entered by some run. -/
def Prog.checkReach (P : Prog) : Bool :=
  (List.range P.n).all fun t => (P.reachSet 0 none).contains t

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

/-- A φ-node does not read a φ-node of a block on a cycle with its own. -/
def Prog.checkScc (P : Prog) : Bool :=
  (List.range P.n).all fun t =>
    match P.block? t with
    | none => false
    | some blk =>
      blk.phis.all fun φ => φ.edges.all fun e =>
        (List.range P.n).all fun q =>
          match P.block? q with
          | none => true
          | some blk' =>
            !(blk'.phis.any (·.dst == e.2)) || P.cannotReach q t || P.cannotReach t q

/-- Everything `wfB` decides but `checkScc`: the checks of a program whose φ-nodes may read
a φ-node of a block on a cycle with their own. `swap_unsound` (Fresh.lean) is such a program. -/
def Prog.wfCore (P : Prog) : Bool :=
  P.n != 0 && P.checkEdges && P.checkReach && P.checkBranch && P.checkEntry
    && P.checkPhis && P.checkUnique && P.checkOrder && P.checkUses

/-- The program is well-formed. -/
def Prog.wfB (P : Prog) : Bool := P.wfCore && P.checkScc

/-- The first check a program fails, in words, for a generator to print. -/
def Prog.wfError (P : Prog) : Option String :=
  if P.n == 0 then some "the program has no block"
  else if !P.checkEdges then some "an edge doesn't go to a block, or goes to the entry"
  else if !P.checkReach then some "a block is not reached from the entry"
  else if !P.checkBranch then some "a branch takes one block twice"
  else if !P.checkEntry then some "the entry block has a φ-node"
  else if !P.checkPhis then some "a φ-node doesn't have one operand per predecessor"
  else if !P.checkUnique then some "a value is defined twice"
  else if !P.checkOrder then some "a log call precedes the call that defines its argument"
  else if !P.checkUses then some "a use is not defined where it is read"
  else if !P.checkScc then some "a φ-node reads a φ-node of a block on a cycle with its own"
  else none

/-- What the theorems may assume of a program: what `wfB` decides, in the terms
the proofs read. -/
structure WF (P : Prog) : Prop where
  nonempty : 0 < P.n
  edges : ∀ p t, t ∈ P.succs p → t < P.n
  /-- Nothing enters the entry, so a run has one entry, at the start. -/
  entry : ∀ p, 0 ∉ P.succs p
  entryPhis : ∀ blk, P.block? 0 = some blk → blk.phis = []
  reachable : ∀ t, t < P.n → ∃ τ, Trail P (t :: τ)
  /-- A value is defined by one block. -/
  unique : ∀ q q' blk blk' x, P.block? q = some blk → P.block? q' = some blk' →
    x ∈ blk.defs → x ∈ blk'.defs → q = q'
  /-- A block does not define a value by a φ-node and by a call. -/
  phiNotCall : ∀ q blk φ, P.block? q = some blk → φ ∈ blk.phis → φ.dst ∉ blk.callDsts
  /-- A φ-node has an operand on every edge into its block. -/
  phiEdges : ∀ t blk φ p, P.block? t = some blk → φ ∈ blk.phis → t ∈ P.succs p →
    ∃ e, φ.edge p = some e
  /-- A φ-node operand is defined where the edge it comes by leaves. -/
  operandDom : ∀ t blk φ p e, P.block? t = some blk → φ ∈ blk.phis → (p, e) ∈ φ.edges →
    ∃ q blk', P.block? q = some blk' ∧ e ∈ blk'.defs ∧ P.Dom q p
  logDom : ∀ t blk a, P.block? t = some blk → Instr.log a ∈ blk.body →
    ∃ q blk', P.block? q = some blk' ∧ a ∈ blk'.defs ∧ P.Dom q t
  callSelfDom : ∀ t blk a, P.block? t = some blk → Instr.callSelf a ∈ blk.body →
    ∃ q blk', P.block? q = some blk' ∧ a ∈ blk'.defs ∧ P.Dom q t
  /-- An argument of a call of another function is defined where the call is. -/
  callFnDom : ∀ t blk g args dst a, P.block? t = some blk → Instr.callFn g args dst ∈ blk.body → a ∈ args →
    ∃ q blk', P.block? q = some blk' ∧ a ∈ blk'.defs ∧ P.Dom q t
  retDom : ∀ t blk a, P.block? t = some blk → blk.term = .ret (some a) →
    ∃ q blk', P.block? q = some blk' ∧ a ∈ blk'.defs ∧ P.Dom q t
  /-- A φ-node does not read a φ-node of a block on a cycle with its own. -/
  phiScc : ∀ t blk φ p e q blk' φ', P.block? t = some blk → φ ∈ blk.phis → (p, e) ∈ φ.edges →
    P.block? q = some blk' → φ' ∈ blk'.phis → φ'.dst = e →
    ¬ (Reach P none q t ∧ Reach P none t q)

end ErrLogReturn
