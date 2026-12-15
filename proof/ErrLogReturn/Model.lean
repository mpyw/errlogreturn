/-!
# The program model

A function body as the analyzer sees it after `buildssa`: blocks in static single
assignment form, joined by edges, with φ-nodes at the merges. The graph may have
cycles: a loop is a path from a block back to one it has entered.

A value here is an error. A call makes a fresh one every time it runs, a φ-node holds one
of its operands, and a log call and a return read one. Most conditions are opaque: both
edges of a branch can be taken. A counter, a number that a loop head steps by a constant,
decides the branch that compares it with a constant (`Cond`). The loop-exit rule reads
those, and so does the rule that a block under comparisons that contradict never runs.

Since a call in a loop runs again, its name is not the identity of the error it returns.
The identity of an error at run time is the call and the point of the run where it ran
(`Ident`), so that the error of one iteration is not the error of the next.
-/

namespace ErrLogReturn

/-- Index of a block in `Prog.blocks`. Block 0 is the entry. -/
abbrev BlockId := Nat

/-- The name of an SSA value that holds an error. -/
abbrev ValId := Nat

/-- The identity of an error at run time: the call that made it, and how many blocks the
run had entered before the call's block. A call that runs once is its own name; a call in
a loop is a different error each time it runs. -/
abbrev Ident := ValId × Nat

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
  /-- A call of the function itself, handing `arg` over as the input that a summary is asked
  about, in a function that has that one input. Its result is not read. Only the summary of the
  function reads it (`MustLog.lean`): the walk does not. -/
  | callSelf (arg : ValId)
  /-- A call of another function of the system, `dst := g(args)`, or `g(args)` with its result
  dropped when `dst` is `none`. The summary of the caller reads it through the summary of `g`
  (`Sys.lean`): an argument that the summary says `g` logs is logged here, and the result may be an
  argument that the summary says `g` returns. `Prog.val` reads the result as a fresh error, as it
  reads every call; what the callee really returned is `Prog.ValR` (`Flows.lean`). The walk does
  not read it. -/
  | callFn (g : Nat) (args : List ValId) (dst : Option ValId)
  deriving Repr, DecidableEq

/-- A comparison of a counter with a constant. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

def CmpOp.holds : CmpOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- The comparison that holds exactly when this one does not (`cond.Negate`). -/
def CmpOp.negate : CmpOp → CmpOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- The condition of a block that branches. Its operands are counters, which are numbers,
not errors, so they have names of their own (`Counter.dst`). A loop whose step never runs has
no counter: its test reads the number the counter starts from, which has a name of its own and
is no block's counter. -/
inductive Cond where
  /-- A condition nothing in the program decides. -/
  | opaque
  /-- A condition computed from the counter `x` that the loop rule cannot read, such as
  `i%2 == 0`. A run takes either edge. -/
  | hard (x : ValId)
  /-- The counter `x`, or the number a counter starts from, compared with the constant `k`:
  `x op k` is the branch's `yes`. -/
  | cmp (x : ValId) (op : CmpOp) (k : Int)
  /-- The error `x` compared with `nil`, as `x == nil` when `yesIsNil` and as `x != nil`
  when not. It is not a counter, so the loop rule does not read it; the summary of a function
  reads it when `x` is the input itself (`summaryNilEdge`), and not a merge that holds it.
  The walk takes either edge. -/
  | nilTest (x : ValId) (yesIsNil : Bool)
  deriving Repr, DecidableEq

/-- Whether the condition is computed from the counter `x` (`loop.Uses`). -/
def Cond.reads : Cond → ValId → Bool
  | .opaque, _ => false
  | .hard y, x => y == x
  | .cmp y _ _, x => y == x
  | .nilTest _ _, _ => false

/-- The operand of a counter on an edge into its block: a constant, or a number the
program is handed (`free`), on an edge from outside the loop, and the counter plus a constant
on an edge from inside it. -/
inductive NumOp where
  | const (k : Int)
  | free
  | add (d : Int)
  deriving Repr, DecidableEq

/-- A numeric φ-node of a loop head. -/
structure Counter where
  dst : ValId
  /-- One operand per predecessor. -/
  edges : List (BlockId × NumOp)
  deriving Repr, DecidableEq

/-- How a block ends. -/
inductive Term where
  | jump (target : BlockId)
  /-- A branch. The condition is `Block.cond`; the walk follows both edges, except a loop
  exit that `Prog.exits` leaves out. -/
  | branch (yes no : BlockId)
  /-- `return arg`. `none` returns `nil`, which carries no error. -/
  | ret (arg : Option ValId)
  deriving Repr, DecidableEq

/-- A basic block: φ-nodes first, then the body, then the terminator. -/
structure Block where
  phis : List Phi
  body : List Instr
  term : Term
  /-- What decides the branch that ends the block, when it is one. -/
  cond : Cond := .opaque
  /-- The numeric φ-nodes of the block, where a counter lives. -/
  counters : List Counter := []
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
  | .callSelf _ => none
  | .callFn _ _ d => d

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
A block a run enters again defines its values again, and `Ident` tells the two apart. -/

/-- The error that `x` holds after a run that entered `τ`, the latest block first.
`none` when `x` has no value yet. -/
def Prog.val (P : Prog) : List BlockId → ValId → Option Ident
  | [], _ => none
  | q :: τ, x =>
    match P.block? q with
    | none => none
    | some blk =>
      if blk.callDsts.contains x then some (x, τ.length)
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

/-- A run that returned. -/
def Prog.returns (P : Prog) (τ : List BlockId) : Option ValId :=
  match τ with
  | [] => none
  | r :: _ =>
    match P.block? r with
    | some { term := .ret (some w), .. } => some w
    | _ => none

end ErrLogReturn
