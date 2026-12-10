/-!
# The program model

A function body as the analyzer sees it after `buildssa`: blocks in static single
assignment form, joined by edges, with φ-nodes at the merges.

The slice this file models is the acyclic one. Every edge goes from a lower block
number to a higher one, so a call runs at most once in an execution and its name
is its identity. Loops need a count on each call; they are a later step of the
roadmap (`mpyw/errlogreturn#55`).

A value here is an error. A call makes a fresh one, a φ-node holds one of its
operands, and a log call and a return read one. Conditions are opaque: both edges
of a branch can be taken. The analyzer decides a condition only when a branch
reads one it already knows, and the programs this model covers have none.
-/

namespace ErrLogReturn

/-- Index of a block in `Prog.blocks`. Block 0 is the entry. -/
abbrev BlockId := Nat

/-- The name of an SSA value that holds an error. -/
abbrev ValId := Nat

/-- A φ-node: `dst` takes the operand of the edge the block was entered by. -/
structure Phi where
  dst : ValId
  /-- One operand per predecessor, as (predecessor, operand). -/
  edges : List (BlockId × ValId)
  deriving Repr, DecidableEq

/-- An instruction of a block's body. -/
inductive Instr where
  /-- `dst := call()`: a call that returns an error no earlier call returned. -/
  | call (dst : ValId)
  /-- A call to a logger with `arg`. -/
  | log (arg : ValId)
  deriving Repr, DecidableEq

/-- How a block ends. -/
inductive Term where
  | jump (target : BlockId)
  /-- A branch on a condition that nothing in the program decides. -/
  | branch (yes no : BlockId)
  /-- `return arg`. `none` returns `nil`, which carries no error. -/
  | ret (arg : Option ValId)
  deriving Repr, DecidableEq

/-- A basic block: φ-nodes first, then the body, then the terminator. -/
structure Block where
  phis : List Phi
  body : List Instr
  term : Term
  deriving Repr, DecidableEq

/-- A function: the entry block is block 0. -/
structure Prog where
  blocks : List Block
  deriving Repr, DecidableEq

def Term.succs : Term → List BlockId
  | .jump t => [t]
  | .branch y n => [y, n]
  | .ret _ => []

def Instr.callDst : Instr → Option ValId
  | .call d => some d
  | .log _ => none

def Block.callDsts (b : Block) : List ValId := b.body.filterMap Instr.callDst

def Block.defs (b : Block) : List ValId := b.phis.map (·.dst) ++ b.callDsts

/-- The operand of `φ` on the edge from `p`, if it has one. -/
def Phi.edge (φ : Phi) (p : BlockId) : Option ValId :=
  (φ.edges.find? (·.1 == p)).map (·.2)

def Prog.n (P : Prog) : Nat := P.blocks.length

def Prog.block? (P : Prog) (t : BlockId) : Option Block := P.blocks[t]?

def Prog.succs (P : Prog) (t : BlockId) : List BlockId :=
  match P.block? t with
  | some b => b.term.succs
  | none => []

def Prog.preds (P : Prog) (t : BlockId) : List BlockId :=
  (List.range P.n).filter fun p => decide (t ∈ P.succs p)

def Prog.allDefs (P : Prog) : List ValId := P.blocks.flatMap Block.defs

/-- The φ-node of block `t` that defines `x`. -/
def Prog.phiOf (P : Prog) (t : BlockId) (x : ValId) : Option Phi :=
  (P.block? t).bind fun b => b.phis.find? (·.dst == x)

/-! ## What a run does

A trail is the blocks a run has entered, the latest first. It is the runtime of the
program, in the sense of the SSA form: a call makes a value, and a φ-node takes the
operand of the edge the run came in on, read as it was before the block was entered.
The identity of an error is the call that made it, which is its own name while a
call runs at most once. -/

/-- The error that `x` holds after a run that entered `τ`, the latest block first.
`none` when `x` has no value yet. -/
def Prog.val (P : Prog) : List BlockId → ValId → Option ValId
  | [], _ => none
  | q :: τ, x =>
    match P.block? q with
    | none => none
    | some blk =>
      if blk.callDsts.contains x then some x
      else match blk.phis.find? (·.dst == x) with
        | some φ =>
          match τ with
          | [] => none
          | p :: _ => (φ.edge p).bind (P.val τ)
        | none => P.val τ x

/-- The runs of the program that reach their latest block: `τ` is a path from the
entry along edges. -/
inductive Trail (P : Prog) : List BlockId → Prop where
  | entry : Trail P [0]
  | step {p t : BlockId} {τ : List BlockId} :
      Trail P (p :: τ) → t ∈ P.succs p → Trail P (t :: p :: τ)

/-- The walks from block `b`: every path along edges, as the blocks entered after
`b`, the latest first. `cur` starts at `b`. A block is entered after its predecessors
only, so the number of blocks bounds the length of a path. -/
def Prog.walks (P : Prog) (b : BlockId) : Nat → List BlockId → List (List BlockId)
  | 0, steps => [steps]
  | n + 1, steps =>
    steps :: (P.succs (steps.headD b)).flatMap fun s => P.walks b n (s :: steps)

/-- Every run from the entry, as the trail it leaves. -/
def Prog.trails (P : Prog) : List (List BlockId) :=
  (P.walks 0 P.n []).map (· ++ [0])

/-- A run that returned. -/
def Prog.returns (P : Prog) (τ : List BlockId) : Option ValId :=
  match τ with
  | [] => none
  | r :: _ =>
    match P.block? r with
    | some { term := .ret (some w), .. } => some w
    | _ => none

end ErrLogReturn
