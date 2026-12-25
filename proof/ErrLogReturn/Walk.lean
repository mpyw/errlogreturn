import ErrLogReturn.Loop

/-!
# The path walk

The port of `checkReturned` and the walker's errors mode (`internal/check.go`,
`internal/walker.go`), for the program model.

From a log call the walk follows every path of the program to a return. Entering a
block resolves its φ-nodes to the edge the path came in on (`checkWalk.enter`). A
φ-node of a block the path has not entered after the log is not resolved, and stands
for itself (`walker.visit`, the `default: w.mark(v)` arm of `*ssa.Phi`). A return is
reported when the error it returns, traced back through the resolved φ-nodes, is the
value the log call logged.

The walk does not take a loop's exit that cannot follow the log (`Prog.exits`).

The walk enters a block once. It does not take an edge into a block it has entered, nor
into the block of the log call (`checkWalk.block`: "A path enters a block once. Round a
loop, the fresh-value rule has already judged it."). What it enters again around a loop is
judged by the fresh-value rule: an origin that a block of the path defines again is a new
error and does not match (`checkShares`, the `fresh` argument).

Each name below says which Go code it follows. The model has no condition the walk
decides, and no wrapper call, so `checkWalk.seen` and `walkerFromCall` have nothing to do
here. The walk follows both edges of a branch even where a counter decides one, except the
loop exits that `Prog.exits` drops. A log call in a block whose branches compare a counter in
ways that contradict is no site of the walk (`Prog.liveSites`, `checkLive`): no run reaches it.
-/

namespace ErrLogReturn

/-- The φ-node of `x` that a walk resolved, and where its operand is read. `τ` is the trail of
the walk, the latest block first, and ends at the block of the log call, which the walk did not
enter, so its φ-nodes stay unresolved (`checkWalk.phis`, filled by `checkWalk.enter`).

The first block of `τ` that has a φ-node for `x` gives its operand on the edge the walk took,
which is the block that follows it in `τ`. The operand is read as it stood when the walk took
that edge, so the trail it is read at is the one before the block (`cond.Path.Edge`): a φ-node of
a block that the walk entered later is not resolved there, and stands for itself. -/
def Prog.resolved (P : Prog) : List BlockId → ValId → Option (ValId × List BlockId)
  | t :: p :: rest, x =>
    match P.phiOf t x with
    | some φ => (φ.edge p).map fun e => (e, p :: rest)
    | none => P.resolved (p :: rest) x
  | _, _ => none

/-- How a value is traced back: through each resolved φ-node to the value it takes, at the trail
the resolution says, and no further than a value that nothing resolves. The list ends at the origin
(`walker.visit`). `res` is the rule that resolves; the walk's is `Prog.resolved`. -/
def trace (res : List BlockId → ValId → Option (ValId × List BlockId)) :
    Nat → List BlockId → ValId → Option (List ValId)
  | 0, _, _ => none
  | n + 1, τ, x =>
    match res τ x with
    | some (e, τ') => (trace res n τ' e).map (x :: ·)
    | none => some [x]

/-- The edges out of `cur` that the walk takes, leaving out those of `ex`. -/
def Prog.walkSuccs (P : Prog) (ex : List (BlockId × BlockId)) (cur : BlockId) : List BlockId :=
  (P.succs cur).filter fun s => !ex.contains (cur, s)

/-- The walks from block `b`: every path along edges, except the exits `ex`, that enters no
block twice and does not enter `b` again, as the blocks entered after `b`, the latest first.
`cur` starts at `b`. -/
def Prog.walksIn (P : Prog) (ex : List (BlockId × BlockId)) (b : BlockId) :
    Nat → List BlockId → List (List BlockId)
  | 0, steps => [steps]
  | n + 1, steps =>
    steps :: (P.walkSuccs ex (steps.headD b)).flatMap fun s =>
      if s == b || steps.contains s then [] else P.walksIn ex b n (s :: steps)

/-- The walks of the analyzer: those that do not take the exits `Prog.exits` drops. -/
def Prog.walks (P : Prog) (b : BlockId) : Nat → List BlockId → List (List BlockId) :=
  P.walksIn (P.exits b) b

/-- One report: a log call, and a path from it to a return that hands back what it
logged. `steps` are the blocks the walk entered after the log's block, the latest
first. -/
structure Report where
  /-- The log call: its block and its index in the body. -/
  site : BlockId × Nat
  /-- The value the log call logs. -/
  logged : ValId
  /-- The block of the return. -/
  ret : BlockId
  steps : List BlockId
  /-- The returned value, then each value it was traced to, ending at the logged one. -/
  chain : List ValId
  deriving Repr

/-- The origin `u` is defined by a block of the walk: the walk entered it again after the
log, so the value is a new one (`checkShares`: `checkIn(fresh, in.Block())`). -/
def Prog.redefined (P : Prog) (steps : List BlockId) (u : ValId) : Bool :=
  steps.any fun t =>
    match P.block? t with
    | some blk => blk.defs.contains u
    | none => false

/-- Whether the walk `steps` from block `b` reaches a return that hands back `v`,
and the chain that shows it. With `fresh` set, an origin that the walk defines again does
not count; without it, this is the rule that compared SSA values alone. -/
def Prog.handsWith (P : Prog) (fresh : Bool) (b : BlockId) (v : ValId) (steps : List BlockId) :
    Option (List ValId) :=
  match P.returns (steps ++ [b]) with
  | none => none
  | some w =>
    match trace P.resolved (P.n + 1) (steps ++ [b]) w with
    | some ch =>
      if ch.getLast? == some v && !(fresh && P.redefined steps v) then some ch else none
    | none => none

/-- The report of the log call at index `i` of block `b`, which logs `v`: the first
of the walks `ws` that reaches a return handing `v` back. -/
def Prog.reportIn (P : Prog) (fresh : Bool) (ws : List (List BlockId)) (b i : Nat) (v : ValId) :
    Option Report :=
  ws.findSome? fun steps =>
    (P.handsWith fresh b v steps).map fun ch =>
      { site := (b, i), logged := v, ret := (steps ++ [b]).headD b, steps, chain := ch }

/-- The report of the log call at index `i` of block `b`, which logs `v`: the first
walk that reaches a return handing `v` back. With `exits` unset, the walk takes every exit
of a loop, which is a rejected rule. -/
def Prog.reportWith (P : Prog) (fresh exits : Bool) (b i : Nat) (v : ValId) : Option Report :=
  P.reportIn fresh (P.walksIn (if exits then P.exits b else []) b P.n []) b i v

/-- The log calls of a body, with their index, from index `k`. -/
def logsFrom : Nat → List Instr → List (Nat × ValId)
  | _, [] => []
  | k, .log a :: rest => (k, a) :: logsFrom (k + 1) rest
  | k, .call _ :: rest => logsFrom (k + 1) rest
  | k, .callSelf _ :: rest => logsFrom (k + 1) rest
  | k, .callFn _ _ _ :: rest => logsFrom (k + 1) rest

/-- Every log call: its block, its index, and the value it logs. -/
def Prog.sites (P : Prog) : List (BlockId × Nat × ValId) :=
  (List.range P.n).flatMap fun b =>
    match P.block? b with
    | none => []
    | some blk => (logsFrom 0 blk.body).map fun (i, a) => (b, i, a)

/-- The log calls that can run: those in a block whose branches do not contradict
(`checkLive`, `Prog.dead`). -/
def Prog.liveSites (P : Prog) : List (BlockId × Nat × ValId) :=
  P.sites.filter fun (b, _, _) => !P.dead b

/-- What the analyzer reports: the log calls that can run and have a report. -/
def Prog.reportsWith (P : Prog) (fresh exits : Bool) : List Report :=
  P.liveSites.filterMap fun (b, i, v) => P.reportWith fresh exits b i v

def Prog.report (P : Prog) := P.reportWith true true
def Prog.reports (P : Prog) := P.reportsWith true true

/-! ## The step budget

The walk of a log call gives up after `checkMaxSteps` blocks, and the log is not reported
(`checkWalk.block`: "A walk that has not settled after this many blocks is given up"). A
walk with no cycle in the way takes one block per path prefix, and the model lists the
prefixes in the order the walk enters them, so the blocks the walk gets to are the first
`budget` of that list. -/

/-- `checkMaxSteps` of `internal/check.go`. -/
def checkMaxSteps : Nat := 4096

/-- What the analyzer reports of a log call when its walk may enter `budget` blocks. -/
def Prog.reportWithin (P : Prog) (budget : Nat) (b i : Nat) (v : ValId) : Option Report :=
  P.reportIn true ((P.walksIn (P.exits b) b P.n []).take budget) b i v

def Prog.reportsWithin (P : Prog) (budget : Nat) : List Report :=
  P.liveSites.filterMap fun (b, i, v) => P.reportWithin budget b i v

/-- The blocks the walk of the log call in block `b` enters: one for each path prefix. -/
def Prog.cost (P : Prog) (b : BlockId) : Nat := (P.walksIn (P.exits b) b P.n []).length

/-- The blocks the walk of a log call in `b` enters, counted without listing the walks:
`acc` is the count so far. Counting stops once it is past `cap`, and then the answer is
only known to be past it (`countWalks_eq`). -/
def Prog.countWalks (P : Prog) (ex : List (BlockId × BlockId)) (b : BlockId) (cap : Nat) :
    Nat → List BlockId → Nat → Nat
  | 0, _, acc => acc + 1
  | n + 1, steps, acc =>
    if cap < acc then acc
    else (P.walkSuccs ex (steps.headD b)).foldl
      (fun a s => if s == b || steps.contains s then a
        else P.countWalks ex b cap n (s :: steps) a) (acc + 1)

/-- No log call's walk is given up. -/
def Prog.withinBudget (P : Prog) (budget : Nat) : Bool :=
  P.sites.all fun (b, _, _) => P.cost b ≤ budget

/-- `withinBudget`, decided without listing a walk past the budget. -/
def Prog.withinBudgetB (P : Prog) (budget : Nat) : Bool :=
  P.sites.all fun (b, _, _) => P.countWalks (P.exits b) b budget P.n [] 0 ≤ budget

/-- The same for the walks that take every exit, which the rule that takes every
exit of a loop walks. They are at least as many, so a program whose walks the analyzer takes can
have more of them than a model run is willing to list. -/
def Prog.withinBudgetAll (P : Prog) (budget : Nat) : Bool :=
  P.sites.all fun (b, _, _) => P.countWalks [] b budget P.n [] 0 ≤ budget

/-! ## What the analyzer replaced

The first rule expanded a φ-node that no walk entered to all
of its edges, so that a log call of it counted as a log call of each. -/

/-- The φ-node that defines `x`, in any block. -/
def Prog.phiAny (P : Prog) (x : ValId) : Option Phi :=
  P.blocks.findSome? fun blk => blk.phis.find? (·.dst == x)

/-- What the expanding rule says a log call of the values `xs` logged: each of them, and what
each edge of a φ-node among them says, for `n` rounds. Each value is listed once, so φ-nodes of a
loop that read each other do not make the list grow with the rounds. -/
def Prog.expanded (P : Prog) : Nat → List ValId → List ValId
  | 0, xs => xs
  | n + 1, xs =>
    let ys := (xs.flatMap fun x => match P.phiAny x with
      | some φ => φ.edges.map (·.2)
      | none => []).eraseDups.filter (!xs.contains ·)
    if ys.isEmpty then xs else P.expanded n (xs ++ ys)

/-- The log call at `b`, under the expanding rule, where `ex` is what it says the call logged:
the walk reaches a return whose origin is one of `ex`. -/
def Prog.expandHands (P : Prog) (b : BlockId) (ex : List ValId) (steps : List BlockId) : Bool :=
  match P.returns (steps ++ [b]) with
  | none => false
  | some w =>
    match trace P.resolved (P.n + 1) (steps ++ [b]) w with
    | some ch => (ch.getLast?).any fun u => ex.contains u && !P.redefined steps u
    | none => false

def Prog.expandReports (P : Prog) : List (BlockId × Nat) :=
  (P.liveSites.filter fun (b, _, v) =>
    (P.walks b P.n []).any (P.expandHands b (P.expanded (P.n + 1) [v]))).map fun (b, i, _) => (b, i)

/-! The second rule read the operand of a resolved φ-node under the resolutions of the whole walk,
not of the walk up to the block. A φ-node that reads a φ-node of a block the walk entered later,
as the φ-nodes of a loop that swap two variables do, then took that block's new operand
(#60). -/

/-- The rule that read each operand by reference: `Prog.resolved`, read at the whole trail. -/
def Prog.resolvedRef (P : Prog) (τ : List BlockId) (x : ValId) : Option (ValId × List BlockId) :=
  (P.resolved τ x).map fun r => (r.1, τ)

/-- The log calls that the rule that reads by reference reports. -/
def Prog.refReports (P : Prog) : List (BlockId × Nat) :=
  (P.liveSites.filter fun (b, _, v) => (P.walks b P.n []).any fun steps =>
    match P.returns (steps ++ [b]) with
    | none => false
    | some w =>
      match trace P.resolvedRef (P.n + 1) (steps ++ [b]) w with
      | some ch => ch.getLast? == some v && !P.redefined steps v
      | none => false).map fun (b, i, _) => (b, i)

/-! ## What happens at run time -/

/-- The log call of `b` that logs `v` runs at the end of `σ`, the run goes on to `τ`
and returns, and the value it returns is the one the log call logged. -/
def Prog.Same (P : Prog) (σ τ : List BlockId) (v : ValId) : Prop :=
  σ <:+ τ ∧ ∃ w id, P.returns τ = some w ∧ P.val σ v = some id ∧ P.val τ w = some id

/-- The runs of `k + 1` blocks. -/
def Prog.layer (P : Prog) : Nat → List (List BlockId)
  | 0 => [[0]]
  | k + 1 => (P.layer k).flatMap fun τ => (P.succs (τ.headD 0)).map (· :: τ)

/-- The runs that enter at most `K` blocks. -/
def Prog.runs (P : Prog) (K : Nat) : List (List BlockId) :=
  (List.range K).flatMap P.layer

/-- `Same`, decided over the runs of at most `K` blocks. -/
def Prog.genuineB (P : Prog) (K : Nat) (b : BlockId) (v : ValId) : Bool :=
  (P.runs K).any fun τ =>
    match P.returns τ with
    | none => false
    | some w =>
      let σ := τ.dropWhile (· != b)
      match P.val σ v, P.val τ w with
      | some a, some c => a == c
      | _, _ => false

/-- The log calls that some run of at most `min (n + 1) 14` blocks logs, and then returns what
it logged. A run that goes round a loop is longer than the blocks of the program, and runs
are listed one by one, so the bound keeps the list short: a log call whose runs are longer may
be missing from it. -/
def Prog.genuine (P : Prog) : List (BlockId × Nat) :=
  (P.sites.filter fun (b, _, v) => P.genuineB (min (P.n + 1) 14) b v).map fun (b, i, _) => (b, i)

/-! ## The rule only adds silence -/

private theorem walksIn_mono {P : Prog} (ex : List (BlockId × BlockId)) (b : BlockId) :
    ∀ (n : Nat) (steps w : List BlockId), w ∈ P.walksIn ex b n steps →
      w ∈ P.walksIn [] b n steps := by
  intro n
  induction n with
  | zero => intro steps w h; simpa [Prog.walksIn] using h
  | succ n ih =>
    intro steps w h
    unfold Prog.walksIn at h ⊢
    rw [List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [List.mem_flatMap] at h ⊢
      obtain ⟨s, hs, hm⟩ := h
      refine ⟨s, ?_, ?_⟩
      · simp only [Prog.walkSuccs, List.mem_filter] at hs ⊢
        exact ⟨hs.1, by simp⟩
      · by_cases hc : (s == b || steps.contains s) = true
        · simp only [hc, ↓reduceIte, List.not_mem_nil] at hm
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact ih _ _ hm

/-- **The loop-exit rule never adds a report.** A log call that the analyzer reports, with the
exits the rule leaves out, is reported by the walk that takes every exit. So the rule can only
make the analyzer silent, and `sound` holds for the walks it keeps. -/
theorem exits_only_silence (P : Prog) (b i : Nat) (v : ValId)
    (h : (P.reportWith true true b i v).isSome = true) :
    (P.reportWith true false b i v).isSome = true := by
  unfold Prog.reportWith Prog.reportIn at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [List.findSome?_isSome_iff] at h ⊢
  obtain ⟨w, hw, hh⟩ := h
  exact ⟨w, walksIn_mono _ _ _ _ _ hw, hh⟩

end ErrLogReturn
