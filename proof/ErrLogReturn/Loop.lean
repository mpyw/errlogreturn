import ErrLogReturn.Dom

/-!
# Counters, and the exits the walk does not take

The port of `loop.Exits` (`internal/loop/loop.go`): from a log call in block `b`, which
loop exits can the walk leave out, because the run cannot take them right after the log.

A loop ends by a test of its counter, and each test ends it at one value of the counter. The
exit is taken right after a log only when the log runs in that iteration. So an exit is kept
when its value is the last one on which the log can run, and every branch that decides the log
leads to it there. Every other exit of a counted loop is dropped. A retry loop that breaks
before logging its last attempt never exits right after a log.

Each name below says which Go function it follows. What the model leaves out, which only
adds silence in Go or does not occur in the programs the model has:

* a counter kept in memory, which a closure captures (`loop.cells`);
* a bound that is not a constant, and so `loop.farHolds` and the bases of `loop.Lin`;
* a test or a guard on two counters at once, or on a counter plus an offset: the extractor
  folds an offset into the constant.

The file ends with the port of the rule of `checkLive` that a block under branches whose
conditions contradict never runs (`Prog.dead`), for comparisons of a counter, or of the number
it starts from, with a constant.
Go reads `i+1 < 3` and `i >= 3` as comparisons of two values, and finds no contradiction; the
generated programs compare the counter itself.
-/

namespace ErrLogReturn

variable {P : Prog}

/-! ## The value of a counter on a run -/

/-- The value counter `x` holds after a run that entered `τ`, the latest block first. At
the head of its loop it takes the operand of the edge the run came in on: a constant, or its
own value at the run's earlier visit plus a constant. -/
def Prog.cval (P : Prog) (x : ValId) : List BlockId → Option Int
  | [] => none
  | t :: rest =>
    match P.block? t with
    | none => none
    | some blk =>
      match blk.counters.find? (·.dst == x) with
      | none => P.cval x rest
      | some c =>
        match rest with
        | [] => none
        | p :: _ =>
          match c.edges.find? (·.1 == p) with
          | some (_, .const k) => some k
          | some (_, .free) => none
          | some (_, .add d) => (P.cval x rest).map (· + d)
          | none => none

/-- The run `p :: τ` may take the edge to `t`: when a counter decides the branch at `p`, the
edge is the one that its value takes. -/
def Prog.canTake (P : Prog) (p : BlockId) (τ : List BlockId) (t : BlockId) : Bool :=
  match P.block? p with
  | some { term := .branch y _, cond := .cmp x op k, .. } =>
    match P.cval x (p :: τ) with
    | some v => if t == y then op.holds v k else !op.holds v k
    | none => true
  | _ => true

/-- The runs that the counters allow: a trail that takes each branch it can. Where the
analyzer's walk follows every edge, a run follows one. -/
inductive Run (P : Prog) : List BlockId → Prop where
  | entry : Run P [0]
  | step {p t : BlockId} {τ : List BlockId} :
      Run P (p :: τ) → t ∈ P.succs p → P.canTake p τ t = true → Run P (t :: p :: τ)

theorem Run.inv {t p : BlockId} {τ : List BlockId} (h : Run P (t :: p :: τ)) :
    Run P (p :: τ) ∧ t ∈ P.succs p ∧ P.canTake p τ t = true := by
  cases h with
  | step h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem Run.trail {τ : List BlockId} (h : Run P τ) : Trail P τ := by
  induction h with
  | entry => exact Trail.entry
  | step _ hs _ ih => exact Trail.step ih hs

/-! ## The loop of a head -/

/-- The immediate dominator of `b` (`ssa.BasicBlock.Idom`). -/
def Prog.idom (P : Prog) (b : BlockId) : Option BlockId :=
  (List.range P.n).find? fun q =>
    q != b && P.domB q b && (List.range P.n).all fun r => r == b || !P.domB r b || P.domB r q

/-- `d`, its dominators, up to the entry: the loop `for h := b; h != nil; h = h.Idom()`. -/
def Prog.domChain (P : Prog) : Nat → BlockId → List BlockId
  | 0, _ => []
  | k + 1, d => d :: (match P.idom d with | some e => P.domChain k e | none => [])

/-- The loop `for d := b; d != nil && d != h; d = d.Idom()`: `d` and its dominators, up to
but not including `h`. -/
def Prog.idomChain (P : Prog) (h : BlockId) : Nat → BlockId → List BlockId
  | 0, _ => []
  | k + 1, d =>
    if d == h then [] else d :: (match P.idom d with | some e => P.idomChain h k e | none => [])

/-- The blocks that lead back to `h` through blocks it dominates, in `k` rounds. -/
def Prog.bodyGrow (P : Prog) (h : BlockId) : Nat → List BlockId → List BlockId
  | 0, acc => acc
  | k + 1, acc =>
    P.bodyGrow h k
      ((acc ++ (acc.filter (· != h)).flatMap fun x => (P.preds x).filter (P.domB h ·)).eraseDups)

/-- The blocks of the loop headed by `h`: those `h` dominates that lead back to it. It is
empty when `h` heads no loop (`loop.body`). -/
def Prog.body (P : Prog) (h : BlockId) : List BlockId :=
  let seeds := (P.preds h).filter (P.domB h ·)
  if seeds.isEmpty then [] else h :: P.bodyGrow h P.n seeds

/-- How a counter steps on every back edge: the same 1 or -1. 0 when a back edge adds
anything else, or the counter is set there (`loop.counterOf`). -/
def Counter.step (c : Counter) (bd : List BlockId) : Int :=
  match c.edges.filter (bd.contains ·.1) with
  | [] => 0
  | (_, .add d) :: rest =>
    if (d == 1 || d == -1) && rest.all (fun e => e.2 == .add d) then d else 0
  | (_, .const _) :: _ => 0
  | (_, .free) :: _ => 0

/-- Whether the counter steps by a constant on every back edge (`loop.otherCounter`). -/
def Counter.steps (c : Counter) (bd : List BlockId) : Bool :=
  (c.edges.filter (bd.contains ·.1)).all fun e =>
    match e.2 with
    | .add d => d != 0
    | .const _ => false
    | .free => false

/-- A branch inside the loop with one edge out of it, on a condition that reads a counter: the
condition, the exit edge's target, and whether the loop goes on when the condition holds
(`loop.exitOf`). -/
def Prog.exitOf (P : Prog) (bd : List BlockId) (p : BlockId) : Option (Cond × BlockId × Bool) :=
  if !bd.contains p then none
  else
    match P.block? p with
    | some { term := .branch y n, cond := cnd, .. } =>
      if y == n || bd.contains y == bd.contains n then none
      else
        match cnd with
        | .opaque => none
        | .nilTest _ _ => none
        | _ => some (cnd, if bd.contains y then n else y, bd.contains y)
    | _ => none

/-- The counter's value in the iteration whose log a test follows, when the loop goes on
while `x op k` holds (`stay`), and the test comes after the log or not (`loop.LastOf`). -/
def lastOf (op : CmpOp) (k : Int) (stay : Bool) (step : Int) (after : Bool) : Option Int :=
  let op := if stay then op else op.negate
  let op := if op == .ne then (if step < 0 then .gt else .lt) else op
  let last : Option Int :=
    if step > 0 && op == .lt then some (k - 1)
    else if step > 0 && op == .le then some k
    else if step < 0 && op == .gt then some (k + 1)
    else if step < 0 && op == .ge then some k
    else none
  last.map fun l => if after then l + step else l

/-- A test of a counter by which a loop ends: the block, the exit edge's target, and the
counter's value at the iteration whose log the exit follows (`loop.exitTest`). -/
structure LoopTest where
  p : BlockId
  exit : BlockId
  value : Int

/-- What a loop's tests of its counter say (`loop.counted`). -/
structure Counted where
  tests : List LoopTest
  step : Int
  /-- Every test was read. -/
  known : Bool
  /-- The last value of the counter on which the log can run. -/
  last : Int

/-- The tests of the counter `c` of the head `h`, by which the loop ends, and the last value
of the counter on which the log in `b` runs (`loop.counterOf`). `none` when no test reads it. -/
def Prog.counted (P : Prog) (b : BlockId) (c : Counter) (bd : List BlockId) : Option Counted :=
  let step := c.step bd
  let res := (List.range P.n).foldl (fun (lc : Counted) p =>
    match P.exitOf bd p with
    | some (cnd, exit, stay) =>
      if !cnd.reads c.dst then lc
      else
        let t : LoopTest := { p, exit, value := 0 }
        if lc.known then
          match cnd with
          | .cmp _ op k =>
            match lastOf op k stay lc.step (p == b || !P.domB p b) with
            | some a =>
              { lc with
                tests := lc.tests ++ [{ t with value := a }]
                last := if lc.tests.isEmpty || (lc.step > 0 && a < lc.last)
                    || (lc.step < 0 && a > lc.last) then a else lc.last }
            | none => { lc with known := false, tests := lc.tests ++ [t] }
          | _ => { lc with known := false, tests := lc.tests ++ [t] }
        else { lc with tests := lc.tests ++ [t] }
    | none => lc) { tests := [], step, known := step != 0, last := 0 }
  if res.tests.isEmpty then none else some res

/-- Whether the condition reads a counter of the head `h` other than `c`, that steps by a
constant on every back edge (`loop.otherCounter`). -/
def Prog.otherCounter (P : Prog) (h : BlockId) (c : Counter) (cnd : Cond) (bd : List BlockId) : Bool :=
  match P.block? h with
  | none => false
  | some blk => blk.counters.any fun o => o.dst != c.dst && cnd.reads o.dst && o.steps bd

/-- The branches that decide whether the log block `b` runs inside the loop of `h`, and that
are not the loop's own tests: the condition at the single predecessor `p` of each block `d`
that dominates `b`, and whether `d` is the edge its condition takes when it holds. -/
def Prog.deciders (P : Prog) (h b : BlockId) (isTest : List BlockId) :
    List (Cond × Bool) :=
  (P.idomChain h P.n b).filterMap fun d =>
    match P.preds d with
    | [p] =>
      match P.block? p with
      | some { term := .branch y n, cond := cnd, .. } =>
        if isTest.contains p || !P.domB h p || y == n then none else some (cnd, d == y)
      | _ => none
    | _ => none

/-- `loop.readsCounter`: a branch of the loop other than its tests reads the counter, to
decide the log block. -/
def Prog.readsCounter (P : Prog) (h b : BlockId) (c : Counter) (isTest : List BlockId)
    (bd : List BlockId) : Bool :=
  (P.deciders h b isTest).any fun (cnd, _) => cnd.reads c.dst || P.otherCounter h c cnd bd

/-- `loop.logsAt`: the log block may run on the last iteration: each branch that decides it and
reads the counter leads to it at the counter's last value. A guard the rule cannot read is
taken to lead away, which leans toward silence. -/
def Prog.logsAt (P : Prog) (h b : BlockId) (c : Counter) (last : Int) (isTest : List BlockId)
    (bd : List BlockId) : Bool :=
  (P.deciders h b isTest).all fun (cnd, yes) =>
    !P.otherCounter h c cnd bd &&
      (!cnd.reads c.dst ||
        match cnd with
        | .cmp _ op k => op.holds last k == yes
        | _ => false)

/-- The exits of the loop headed by `h` that the walk from a log in `b` leaves out. -/
def Prog.exitsAt (P : Prog) (b h : BlockId) : List (BlockId × BlockId) :=
  let bd := P.body h
  if !bd.contains b then []
  else
    match P.block? h with
    | none => []
    | some blk =>
      blk.counters.flatMap fun c =>
        match P.counted b c bd with
        | none => []
        | some lc =>
          let isTest := lc.tests.map (·.p)
          -- A loop with one test ends only by it, on whatever value. A log that no branch
          -- on the counter decides runs on that one.
          if lc.tests.length == 1 && !P.readsCounter h b c isTest bd then []
          else
            lc.tests.filterMap fun t =>
              if !lc.known || t.value != lc.last || !P.logsAt h b c lc.last isTest bd
              then some (t.p, t.exit) else none

/-- `loop.Exits`: the edges the walk from a log call in `b` does not take. -/
def Prog.exits (P : Prog) (b : BlockId) : List (BlockId × BlockId) :=
  (P.domChain P.n b).flatMap (P.exitsAt b)

/-! ## A log call no run reaches -/

/-- The comparisons of numbers that the branches `b` sits under fix (`checkConditions`): a
block `d` that dominates `b`, and is entered only from a branch on `x op k`, fixes it to hold
when `d` is the branch's `yes`. -/
def Prog.fixedAt (P : Prog) (b : BlockId) : List (ValId × CmpOp × Int × Bool) :=
  (P.domChain P.n b).filterMap fun d =>
    match P.preds d with
    | [p] =>
      match P.block? p with
      | some { term := .branch y n, cond := .cmp x op k, .. } =>
        if y == n then none else some (x, op, k, d == y)
      | _ => none
    | _ => none

/-- The value `v` of the counter `x` meets each comparison of it in `fs`. -/
def meetsAll (fs : List (ValId × CmpOp × Int × Bool)) (x : ValId) (v : Int) : Bool :=
  fs.all fun (y, op, k, yes) => y != x || op.holds v k == yes

/-- The comparisons that the branches `b` sits under fix contradict: no value of one counter
meets them all, as `i < 3` and `i >= 3` do, so `b` never runs (`checkLive`, through
`checkConditions`, #70). If a value meets them all, then the least or the greatest one does,
or one next to a constant that `!=` leaves out, so the values tried are the constants and
those next to them. -/
def Prog.dead (P : Prog) (b : BlockId) : Bool :=
  let fs := P.fixedAt b
  fs.any fun (x, _, _, _) =>
    !fs.any fun (y, _, k, _) => y == x && [k - 1, k, k + 1].any (meetsAll fs x)

end ErrLogReturn
