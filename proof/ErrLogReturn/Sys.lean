import ErrLogReturn.MustLog

/-!
# Functions that call each other

`MustLog.lean` proves the summary of one function. A summary is built from the summaries of
what the function calls (`summaryLogs`, through `sinkAt`): a call to a helper that logs its
input `k` is a log of the argument it is handed there. This file is the system of such
functions, and what the proofs say of it:

* **Composition** (`Sys.logs_sound`): a summary that is built from summaries that are sound
  is sound. The statement is about any assignment of summaries that each function's rule
  accepts when it reads the assignment itself (a post-fixed point of the rule).
* **Mutual recursion**: the analyzer stores a summary before it fills it in, so a call that
  comes back to a function being summarized reads a summary that logs nothing
  (`Sys.summarize`, which ports `checker.summary`). What it stores is such an assignment
  (`Sys.analyze_post`), so it is sound whatever order the functions are met in, and what it
  gives up is a miss (`mutual_miss`), as `recursive_miss` is for one function.

The input of a function is a call of its entry block, as in `MustLog.lean`, and the functions
here have no cycle in their own blocks (`Prog.Forward`). A call hands a value of the caller to
the input of the callee. Its result, when the call has one, may be an input of the callee that the
callee returns: the summary's `flows` says which (`flowsFrom`, `Sys.flowsAll`), and `Flows.lean`
proves that rule. The analyzer reads a logged call result through `mustFlows`, the inputs that the
callee returns on every return that is not nil (`carriesCall`, `Sys.mustFlowsAll`).
`Prog.Logged` reads a call result as a fresh error, so `logs_sound` holds where the analyzer's
reading counts no more than the one that follows no call result (`carriesSoundB`). Reading a logged
call result through `flows`, a may-flow inside a must rule, is the counterexample `pick_unsound` in
`Flows.lean` (#62).
-/

namespace ErrLogReturn

variable {P : Prog}

/-- A function of a system: its body, its error parameters in order (each a call of the entry
block), and the functions it calls in the order the analyzer first asks for their summaries
(`summaryLogs` scans `fn.Blocks`, and each call it meets asks for its callee's summary). -/
structure Fn where
  prog : Prog
  inputs : List ValId
  asks : List Nat
  deriving Repr, DecidableEq

/-- A system of functions, numbered by position. -/
abbrev Sys := List Fn

/-- The callee and the arguments of a call, as the function `self` makes it. A call of the
function itself hands its one argument to its one input. -/
def Instr.callOf (self : Nat) : Instr → Option (Nat × List ValId)
  | .callSelf a => some (self, [a])
  | .callFn h args _ => some (h, args)
  | .call _ => none
  | .log _ => none

def Instr.isCall : Instr → Bool
  | .callSelf _ => true
  | .callFn _ _ _ => true
  | .call _ => false
  | .log _ => false

theorem Instr.callOf_isCall {self : Nat} {i : Instr} {c : Nat × List ValId}
    (h : i.callOf self = some c) : i.isCall = true := by
  cases i <;> simp_all [Instr.callOf, Instr.isCall]

/-! ## Call results and `flows`

`checker.summary` fills `flows[i]`, the results that input `i` may reach, by walking back from
each returned value (`walkerInputs`): a φ-node reaches what any of its edges reaches, and the result
of a call `h(args)` reaches what argument `k` reaches when `h`'s `flows` says that its input `k`
reaches the result (`walker.call`, `calleeFlows`). That is a may rule, and its table is the least
one that the rule keeps (`flowsAll`). -/

def argCarries (carries : ValId → Bool) (args : List ValId) (k : Nat) : Bool :=
  match args[k]? with
  | some a => carries a
  | none => false

/-- The values an instruction reads: the argument of a log call and the arguments of a call. -/
def Instr.reads : Instr → List ValId
  | .log a => [a]
  | .callSelf a => [a]
  | .callFn _ args _ => args
  | .call _ => []

/-- `x` is the result of a call `h(args)` for which `f h args` holds. -/
def Prog.resultAny (P : Prog) (x : ValId) (f : Nat → List ValId → Bool) : Bool :=
  P.blocks.any fun blk => blk.body.any fun i =>
    match i with
    | .callFn h args (some y) => y == x && f h args
    | _ => false

/-- `x` may hold the input `p` (`walkerInputs`, which expands a φ-node to all of its edges): it is
`p`, a φ-node one edge of which may, or the result of a call `h(args)` with an argument `k` that
may, where the view `v` says that `h` returns its input `k`. -/
def Prog.flowsFrom (P : Prog) (v : Nat → Nat → Bool) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      P.blocks.any (fun blk => blk.phis.any fun φ =>
        φ.dst == x && φ.edges.any fun e => P.flowsFrom v p n e.2) ||
      P.resultAny x fun h args =>
        (List.range args.length).any fun k => v h k && argCarries (P.flowsFrom v p n) args k

/-- `carries`, with the result of a call `h(args)` read as the analyzer's must walk reads it
(`walkerMustInputs`, which reaches `walker.call` and `calleeFlows`): it carries `p` when an argument
`k` does that the view `v` says the callee returns. The analyzer's view is `mustFlowsAll`; with
`flowsAll`, a may-flow, it is the rule of `pick_unsound` (#62). -/
def Prog.carriesCall (P : Prog) (v : Nat → Nat → Bool) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      (match P.phiAny x with
        | some φ => !φ.edges.isEmpty && φ.edges.all fun e => P.carriesCall v p n e.2
        | none => false) ||
      P.resultAny x fun h args =>
        (List.range args.length).any fun k => v h k && argCarries (P.carriesCall v p n) args k

def Sys.byInput (S : Sys) (g j : Nat) (f : Prog → ValId → Bool) : Bool :=
  match S[g]? with
  | none => false
  | some fn =>
    match fn.inputs[j]? with
    | none => false
    | some p => f fn.prog p

/-- Some block of the program returns a value that `f` holds of. -/
def Prog.retAny (P : Prog) (f : ValId → Bool) : Bool :=
  P.returnBlocks.any fun r => (P.returns [r]).any f

/-- The rule for `flows[j]` of function `g`, reading the callees' `flows` from `v`: some return may
hand back input `j`. The fuel is enough when every operand is defined before its user in
`allDefs` (`Prog.DefOrder`). -/
def Sys.G (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.retAny (P.flowsFrom v p (P.allDefs.length + 1))

/-- A table of summaries, a row for each function and a place in it for each input. -/
abbrev Table := List (List Bool)

/-- What the table says of input `j` of function `g`; a place it has no row for is false. -/
def Table.get (t : Table) (g j : Nat) : Bool := ((t[g]?).bind (·[j]?)).getD false

/-- From a table, repeat `f` up to `n` times, and stop when it changes nothing. -/
def Table.iter (f : Table → Table) : Nat → Table → Table
  | 0, t => t
  | n + 1, t =>
    let t' := f t
    if t' == t then t else Table.iter f n t'

/-- A table with a place for every input of the system, each set to `b`. -/
def Sys.fill (S : Sys) (b : Bool) : Table := S.map fun fn => fn.inputs.map fun _ => b

/-- A rule, for every input, reading a table. -/
def Sys.stepBy (S : Sys) (rule : (Nat → Nat → Bool) → Nat → Nat → Bool) (t : Table) : Table :=
  (List.range S.length).map fun g =>
    (List.range ((S[g]?.map fun fn => fn.inputs.length).getD 0)).map fun j => rule t.get g j

/-- The number of inputs of the system. -/
def Sys.inputCount (S : Sys) : Nat := (S.map fun fn => fn.inputs.length).sum

/-- The `flows` of the system: the least table that the rule keeps, found by repeating it from a
table where nothing flows, as often as there are inputs. -/
def Sys.flowsAll (S : Sys) (g j : Nat) : Bool :=
  (Table.iter (S.stepBy S.G) (S.inputCount + 1) (S.fill false)).get g j

/-- `flowsAll` is closed under the rule, for every input that exists, which `Flows.lean` needs. -/
def Sys.flowsFixB (S : Sys) : Bool :=
  (List.range S.length).all fun g =>
    (List.range ((S[g]?.map fun fn => fn.inputs.length).getD 0)).all fun j =>
      !S.G S.flowsAll g j || S.flowsAll g j

/-- The rule for `mustFlows[j]` of function `g` (`summaryReturns`), reading the callees' from `v`:
every return that hands back a value hands back input `j`, read as a logged value is read
(`carriesCall`). A return of nil (`.ret none`) neither carries the input nor leaves it out
(`summaryCarries`): a wrapper returns nil for nil, and which path the return is on does not count.
The model has no nil operand of a φ-node; the analyzer reads one as this return, copied into the
predecessor of its edge. -/
def Sys.GMust (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p =>
    P.returnBlocks.all fun r => (P.returns [r]).all (P.carriesCall v p (P.allDefs.length + 1))

/-- **A nil return never removes a must-flow.** The rule for `mustFlows` holds exactly when every
return that hands back a value carries the input: a return of nil, wherever it is, asks nothing. -/
theorem Sys.GMust_iff {S : Sys} {v : Nat → Nat → Bool} {g j : Nat} {fn : Fn} {p : ValId}
    (hg : S[g]? = some fn) (hj : fn.inputs[j]? = some p) :
    S.GMust v g j = true ↔ ∀ r ∈ fn.prog.returnBlocks, ∀ w, fn.prog.returns [r] = some w →
      fn.prog.carriesCall v p (fn.prog.allDefs.length + 1) w = true := by
  unfold Sys.GMust Sys.byInput
  rw [hg]
  simp only [hj, List.all_eq_true]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  cases fn.prog.returns [r] <;> simp

/-- The `mustFlows` of the system: the greatest table that the rule keeps, found by repeating it
from a table where every input is carried, as `summaryFlows` narrows it, so that a recursive
wrapper keeps what it carries. Like the analyzer, it keeps only what `flowsAll` has too: a function
with no return carries nothing. -/
def Sys.mustFlowsAll (S : Sys) (g j : Nat) : Bool :=
  S.flowsAll g j && (Table.iter (S.stepBy S.GMust) (S.inputCount + 1) (S.fill true)).get g j

/-! ## The rule

`logsSys` is `logsBy` with a log of an argument that a callee logs counted as a log. -/

/-- Block `b` logs the input, in the view `v` of the callees: it has a log call whose argument
carries it, or a call to a function `h` whose input `k` is logged in `v` (`sinkAt`), with an
argument `k` that carries it. A call of the function itself reads input 0 of `self`. -/
def Prog.genSys (P : Prog) (self : Nat) (v : Nat → Nat → Bool) (carries : ValId → Bool)
    (b : BlockId) : Bool :=
  match P.block? b with
  | none => false
  | some blk =>
    blk.body.any fun i =>
      match i with
      | .log a => carries a
      | .call _ => false
      | .callSelf a => v self 0 && carries a
      | .callFn h args _ => (List.range args.length).any fun k => v h k && argCarries carries args k

/-- The summary's `logs` of an input (`summaryLogs`), from the view `v` of what the callees log. -/
def Prog.logsSys (P : Prog) (self : Nat) (v : Nat → Nat → Bool) (carries : ValId → Bool)
    (nil : BlockId → BlockId → Bool) : Bool :=
  !P.returnBlocks.isEmpty &&
    P.returnBlocks.all fun r => P.allPaths nil (P.genSys self v carries) P.n r

/-- What the analyzer reads a value of function `fn` as carrying of the input `p`: `carriesCall`,
with what the callees return on every return from `mustFlowsAll`. -/
def Sys.carriesOf (S : Sys) (P : Prog) (p : ValId) : ValId → Bool :=
  P.carriesCall S.mustFlowsAll p (P.allDefs.length + 1)

/-- The rule for input `j` of function `g`, reading what the callees log from `v`. -/
def Sys.F (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  match S[g]? with
  | none => false
  | some fn =>
    match fn.inputs[j]? with
    | none => false
    | some p => fn.prog.logsSys g v (S.carriesOf fn.prog p) (fn.prog.nilEdge p)

/-- A view that logs no more than another. -/
def ViewLe (v w : Nat → Nat → Bool) : Prop := ∀ h k, v h k = true → w h k = true

theorem ViewLe.refl (v : Nat → Nat → Bool) : ViewLe v v := fun _ _ h => h

theorem ViewLe.trans {u v w : Nat → Nat → Bool} (h1 : ViewLe u v) (h2 : ViewLe v w) : ViewLe u w :=
  fun a b h => h2 a b (h1 a b h)

theorem allPaths_mono {nil : BlockId → BlockId → Bool} {gen gen' : BlockId → Bool}
    (hg : ∀ b, gen b = true → gen' b = true) :
    ∀ (f : Nat) (b : BlockId), P.allPaths nil gen f b = true → P.allPaths nil gen' f b = true := by
  intro f
  induction f with
  | zero => intro b h; simp [Prog.allPaths] at h
  | succ f ih =>
    intro b h
    simp only [Prog.allPaths, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h ⊢
    rcases h with h | ⟨hne, hall⟩
    · exact Or.inl (hg b h)
    · refine Or.inr ⟨hne, fun q hq => ?_⟩
      rcases hall q hq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (ih q h1)

theorem genSys_mono {self : Nat} {v w : Nat → Nat → Bool} (hvw : ViewLe v w) (carries : ValId → Bool)
    (b : BlockId) : P.genSys self v carries b = true → P.genSys self w carries b = true := by
  unfold Prog.genSys
  cases hb : P.block? b with
  | none => simp
  | some blk =>
    simp only [List.any_eq_true]
    rintro ⟨i, hi, hg⟩
    refine ⟨i, hi, ?_⟩
    cases i with
    | call d => simp at hg
    | log a => simpa using hg
    | callSelf a =>
      simp only [Bool.and_eq_true] at hg ⊢
      exact ⟨hvw _ _ hg.1, hg.2⟩
    | callFn h args dst =>
      simp only [List.any_eq_true, Bool.and_eq_true] at hg ⊢
      obtain ⟨k, hk, h1, h2⟩ := hg
      exact ⟨k, hk, hvw _ _ h1, h2⟩

theorem Sys.F_mono (S : Sys) {v w : Nat → Nat → Bool} (hvw : ViewLe v w) {g j : Nat}
    (h : S.F v g j = true) : S.F w g j = true := by
  unfold Sys.F at h ⊢
  cases hg : S[g]? with
  | none => simp [hg] at h
  | some fn =>
    simp only [hg] at h ⊢
    cases hj : fn.inputs[j]? with
    | none => simp [hj] at h
    | some p =>
      simp only [hj] at h ⊢
      simp only [Prog.logsSys, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun r hr => allPaths_mono (fun b => genSys_mono hvw _ b) _ _ (h.2 r hr)⟩

/-- A function that has a rule for an input exists, and so does its input. -/
theorem Sys.F_valid (S : Sys) {v : Nat → Nat → Bool} {g j : Nat} (h : S.F v g j = true) :
    ∃ fn p, S[g]? = some fn ∧ fn.inputs[j]? = some p := by
  unfold Sys.F at h
  cases hg : S[g]? with
  | none => simp [hg] at h
  | some fn =>
    simp only [hg] at h
    cases hj : fn.inputs[j]? with
    | none => simp [hj] at h
    | some p => exact ⟨fn, p, rfl, hj⟩

/-- The analyzer's reading of what a value carries counts no more than the reading that follows no
call result (`carries`), on every value that a log call or a call reads, for every input. Where it
holds, the rule is sound (`logs_sound`). It fails where a log reads the result of a call that
returns the input on every return: the analyzer counts that log (`wrap_logs` in `Flows.lean`), and
`Prog.Logged`, which reads a call result as a fresh error, does not. -/
def Sys.carriesSoundB (S : Sys) : Bool :=
  S.all fun fn => fn.inputs.all fun p => fn.prog.blocks.all fun blk => blk.body.all fun i =>
    i.reads.all fun a => !S.carriesOf fn.prog p a || fn.prog.carries p (fn.prog.n + 1) a

theorem argCarries_le {c c' : ValId → Bool} {args : List ValId}
    (h : ∀ a ∈ args, c a = true → c' a = true) (k : Nat) :
    argCarries c args k = true → argCarries c' args k = true := by
  unfold argCarries
  cases ha : args[k]? with
  | none => simp
  | some a => exact h a (List.mem_of_getElem? ha)

/-- `genSys` reads `carries` only on what a log call or a call reads, and counts more where it
carries more. -/
theorem genSys_le {self : Nat} {v : Nat → Nat → Bool} {c c' : ValId → Bool} (b : BlockId)
    (h : ∀ blk, P.block? b = some blk → ∀ i ∈ blk.body, ∀ a ∈ i.reads, c a = true → c' a = true) :
    P.genSys self v c b = true → P.genSys self v c' b = true := by
  unfold Prog.genSys
  cases hb : P.block? b with
  | none => simp
  | some blk =>
    have hi := h blk hb
    simp only [List.any_eq_true]
    rintro ⟨i, him, hg⟩
    refine ⟨i, him, ?_⟩
    have hr := hi i him
    cases i with
    | call d => exact hg
    | log a => exact hr a (by simp [Instr.reads]) hg
    | callSelf a =>
      simp only [Bool.and_eq_true] at hg ⊢
      exact ⟨hg.1, hr a (by simp [Instr.reads]) hg.2⟩
    | callFn g args dst =>
      simp only [List.any_eq_true, Bool.and_eq_true] at hg ⊢
      obtain ⟨k, hk, h1, h2⟩ := hg
      exact ⟨k, hk, h1, argCarries_le (fun a ha => hr a ha) k h2⟩

/-- Where `carriesSoundB` holds, what the rule accepts reading the analyzer's `carriesOf`, it
accepts reading `carries`. -/
theorem Sys.F_carries {S : Sys} (hcs : S.carriesSoundB = true) {v : Nat → Nat → Bool} {g j : Nat}
    {fn : Fn} {p : ValId} (hg : S[g]? = some fn) (hj : fn.inputs[j]? = some p) :
    S.F v g j = true →
      fn.prog.logsSys g v (fn.prog.carries p (fn.prog.n + 1)) (fn.prog.nilEdge p) = true := by
  unfold Sys.F
  rw [hg]
  simp only [hj]
  have hgen : ∀ b, fn.prog.genSys g v (S.carriesOf fn.prog p) b = true →
      fn.prog.genSys g v (fn.prog.carries p (fn.prog.n + 1)) b = true :=
    fun b => genSys_le b fun blk hb i hi a ha => by
      have hblk : blk ∈ fn.prog.blocks := by
        unfold Prog.block? at hb
        exact List.mem_of_getElem? hb
      have h1 := List.all_eq_true.mp hcs fn (List.mem_of_getElem? hg)
      have h2 := List.all_eq_true.mp h1 p (List.mem_of_getElem? hj)
      have h3 := List.all_eq_true.mp h2 blk hblk
      have h4 := List.all_eq_true.mp h3 i hi
      have h5 := List.all_eq_true.mp h4 a ha
      intro hc
      simpa [hc] using h5
  simp only [Prog.logsSys, Bool.and_eq_true, List.all_eq_true]
  exact fun h => ⟨h.1, fun r hr => allPaths_mono hgen _ _ (h.2 r hr)⟩

/-- The run `τ` of the function `self` handed `p` to a call whose callee `summ` says logs the
argument: the call is in a block that `τ` entered, and the argument is the input `p` there. -/
def Prog.CallsLogging (P : Prog) (self : Nat) (summ : Nat → Nat → Bool) (τ : List BlockId)
    (p : ValId) : Prop :=
  ∃ ρ q blk i h args k a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧ i ∈ blk.body ∧
    i.callOf self = some (h, args) ∧ args[k]? = some a ∧ summ h k = true ∧ P.val ρ a = some (p, 0)

theorem Prog.CallsLogging.cons {self : Nat} {summ : Nat → Nat → Bool} {q : BlockId}
    {τ : List BlockId} {p : ValId} (h : P.CallsLogging self summ τ p) :
    P.CallsLogging self summ (q :: τ) p := by
  obtain ⟨ρ, q', blk, i, h', args, k, a, hs, hh, hb, hi, hc, ha, hk, hv⟩ := h
  exact ⟨ρ, q', blk, i, h', args, k, a, hs.trans (List.suffix_cons _ _), hh, hb, hi, hc, ha, hk, hv⟩

/-- A run reaches `b` having logged `p`, or handed it to a call that is said to log it, when the
summary says every path to `b` does. -/
theorem allPaths_run (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p)
    {self : Nat} {summ : Nat → Nat → Bool} :
    ∀ (f : Nat) (b : BlockId) (τ : List BlockId), Trail P (b :: τ) → P.AvoidsNil p (b :: τ) →
      (b :: τ).length ≤ f →
      P.allPaths (P.nilEdge p) (P.genSys self summ (P.carries p (P.n + 1))) f b = true →
      P.Logged (b :: τ) p ∨ P.CallsLogging self summ (b :: τ) p := by
  intro f
  induction f with
  | zero => intro b τ _ _ hl; simp at hl
  | succ f ih =>
    intro b τ hτ hnil hl h
    simp only [Prog.allPaths, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h with hg | ⟨hne, hall⟩
    · -- the block logs it
      unfold Prog.genSys at hg
      cases hb : P.block? b with
      | none => simp [hb] at hg
      | some blk =>
        simp only [hb, List.any_eq_true] at hg
        obtain ⟨i, hi, hgi⟩ := hg
        cases i with
        | call d => simp at hgi
        | log a =>
          have hv : P.val (b :: τ) a ≠ none := hwf.val_log hτ rfl hb hi
          exact Or.inl ⟨b :: τ, b, blk, a, List.suffix_refl _, rfl, hb, hi,
            carries_val hwf hfw hp _ a hgi _ hτ hv⟩
        | callSelf a =>
          simp only [Bool.and_eq_true] at hgi
          have hv : P.val (b :: τ) a ≠ none := hwf.val_callSelf hτ rfl hb hi
          exact Or.inr ⟨b :: τ, b, blk, .callSelf a, self, [a], 0, a, List.suffix_refl _, rfl, hb, hi,
            rfl, rfl, hgi.1, carries_val hwf hfw hp _ a hgi.2 _ hτ hv⟩
        | callFn h args dst =>
          simp only [List.any_eq_true, Bool.and_eq_true] at hgi
          obtain ⟨k, -, hk, hc⟩ := hgi
          unfold argCarries at hc
          cases ha : args[k]? with
          | none => simp [ha] at hc
          | some a =>
            simp only [ha] at hc
            have hamem : a ∈ args := List.mem_of_getElem? ha
            have hv : P.val (b :: τ) a ≠ none := hwf.val_callFn hτ rfl hb hi hamem
            exact Or.inr ⟨b :: τ, b, blk, .callFn h args dst, h, args, k, a, List.suffix_refl _, rfl, hb, hi,
              rfl, ha, hk, carries_val hwf hfw hp _ a hc _ hτ hv⟩
    · -- every block before it does
      cases τ with
      | nil =>
        exfalso
        cases hτ with
        | entry =>
          have : (P.preds 0).isEmpty = true := by
            simp only [Prog.preds, List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_range,
              decide_eq_true_eq]
            intro q _ hq
            exact hwf.entry q hq
          rw [this] at hne
          exact absurd hne (by decide)
      | cons q τ' =>
        have hqb : q ∈ P.preds b := by
          have hs := hτ.succ
          have hqn := Trail.lt_n hwf.nonempty hfw hτ.tail
          simp [Prog.preds, hs, hqn]
        have hlq : (q :: τ').length ≤ f := by simp at hl ⊢; omega
        obtain ⟨hnq, hnil'⟩ : P.nilEdge p q b = false ∧ P.AvoidsNil p (q :: τ') := by
          simpa only [Prog.AvoidsNil] using hnil
        have hq : P.allPaths (P.nilEdge p) (P.genSys self summ (P.carries p (P.n + 1))) f q = true := by
          rcases hall q hqb with h1 | h1
          · rw [hnq] at h1; exact absurd h1 (by decide)
          · exact h1
        rcases ih q τ' hτ.tail hnil' hlq hq with
          ⟨ρ, q', blk, a, hs, hh, hb, hi, hv⟩ | hc
        · exact Or.inl ⟨ρ, q', blk, a, hs.trans (List.suffix_cons _ _), hh, hb, hi, hv⟩
        · exact Or.inr hc.cons

/-- A run that reaches a return that the summary covers logged the input, or handed it to a call
that the summary says logs it. -/
theorem logsSys_paths (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) {self : Nat}
    {summ : Nat → Nat → Bool}
    (h : P.logsSys self summ (P.carries p (P.n + 1)) (P.nilEdge p) = true)
    {τ : List BlockId} {r : BlockId} (hτ : Trail P τ) (hnil : P.AvoidsNil p τ)
    (hr : τ.head? = some r) (hret : ∃ blk x, P.block? r = some blk ∧ blk.term = .ret x) :
    P.Logged τ p ∨ P.CallsLogging self summ τ p := by
  obtain ⟨τ', rfl⟩ := head_cons hr
  obtain ⟨blk, x, hb, ht⟩ := hret
  have hrn := Trail.lt_n hwf.nonempty hfw hτ
  have hmem : r ∈ P.returnBlocks := by
    simp only [Prog.returnBlocks, List.mem_filter, List.mem_range, hrn, true_and, hb]
    rcases blk with ⟨ph, bd, tm, cd, cs⟩
    simp only at ht
    subst ht
    rfl
  simp only [Prog.logsSys, Bool.and_eq_true, List.all_eq_true] at h
  refine allPaths_run hwf hfw hp P.n r τ' hτ hnil ?_ (h.2 r hmem)
  have h1 := Trail.length_le (fun p t hs => (hfw p t hs).1) hτ
  have h2 : @LT.lt Nat _ r P.n := hrn
  exact Nat.le_trans h1 (Nat.succ_le_of_lt h2)

/-- An operand of a φ-node, and an argument of a call that has a result, comes earlier in
`allDefs` than the value it defines. A program with no cycle that `wfB` accepts has it, since a
definition dominates its uses; a loop does not, so it is a check of the system and not of `wfB`. -/
def Prog.DefOrder (P : Prog) : Prop :=
  (∀ blk ∈ P.blocks, ∀ φ ∈ blk.phis, ∀ e ∈ φ.edges, P.allDefs.idxOf e.2 < P.allDefs.idxOf φ.dst) ∧
  (∀ blk ∈ P.blocks, ∀ h args x, Instr.callFn h args (some x) ∈ blk.body → ∀ a ∈ args,
    P.allDefs.idxOf a < P.allDefs.idxOf x)

/-- `DefOrder`, decided. -/
def Prog.defOrderB (P : Prog) : Bool :=
  P.blocks.all fun blk =>
    blk.phis.all (fun φ => φ.edges.all fun e => decide (P.allDefs.idxOf e.2 < P.allDefs.idxOf φ.dst)) &&
    blk.body.all fun i =>
      match i with
      | .callFn _ args (some x) => args.all fun a => decide (P.allDefs.idxOf a < P.allDefs.idxOf x)
      | _ => true

theorem Prog.defOrderB_sound (h : P.defOrderB = true) : P.DefOrder := by
  unfold Prog.defOrderB at h
  constructor
  · intro blk hb φ hφ e he
    have := List.all_eq_true.mp h blk hb
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp (List.all_eq_true.mp this.1 φ hφ) e he
    simpa using this
  · intro blk hb g args x hi a ha
    have := List.all_eq_true.mp h blk hb
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 _ hi
    have := List.all_eq_true.mp this a ha
    simpa using this

/-! ## Composition

A run of a function at depth `d` makes calls that nest at most `d` deep. At depth 0 it makes
none. A call logs the argument it hands over when, on every run of the callee at a lower depth
that was handed a real error, the callee logged its own input (`LogsDeep`, as for the call of the
function itself in `MustLog.lean`). -/

/-- The programs the rule covers: each function is well-formed with no cycle of its own, and its
inputs are calls of its entry block. -/
structure Sys.WF (S : Sys) : Prop where
  prog : ∀ (g : Nat) (fn : Fn), S[g]? = some fn → ErrLogReturn.WF fn.prog ∧ fn.prog.Forward
  input : ∀ (g : Nat) (fn : Fn) (j : Nat) (p : ValId), S[g]? = some fn → fn.inputs[j]? = some p →
    fn.prog.IsInput p
  /-- What the fuel of `flowsFrom` needs (`Flows.lean`). -/
  order : ∀ (g : Nat) (fn : Fn), S[g]? = some fn → fn.prog.DefOrder

/-- A run that completed at depth `d`: a trail that returned and, at depth 0, enters no block
that makes a call. -/
def Prog.DoneS (P : Prog) (d : Nat) (τ : List BlockId) : Prop :=
  Trail P τ ∧ P.Returned τ ∧
    (d = 0 → ∀ q blk i, q ∈ τ → P.block? q = some blk → i ∈ blk.body → i.isCall = false)

/-- The input `p` of function `g` is logged by the run `τ`, or, at depth `d + 1`, handed to a
call whose callee logs the input it is handed on every run of lower depth that was handed a real
error. -/
def Sys.LogsDeep (S : Sys) : Nat → Nat → ValId → List BlockId → Prop
  | 0, g, p, τ => ∃ fn, S[g]? = some fn ∧ fn.prog.Logged τ p
  | d + 1, g, p, τ => ∃ fn, S[g]? = some fn ∧
      (fn.prog.Logged τ p ∨
        ∃ (ρ : List BlockId) (q : BlockId) (blk : Block) (i : Instr) (h : Nat) (args : List ValId)
          (k : Nat) (a p' : ValId), ρ <:+ τ ∧ ρ.head? = some q ∧ fn.prog.block? q = some blk ∧
          i ∈ blk.body ∧ i.callOf g = some (h, args) ∧ args[k]? = some a ∧
          fn.prog.val ρ a = some (p, 0) ∧ (S[h]?.bind fun f => f.inputs[k]?) = some p' ∧
          ∀ σ, (∃ f, S[h]? = some f ∧ f.prog.DoneS d σ ∧ f.prog.AvoidsNil p' σ) →
            S.LogsDeep d h p' σ)

/-- **Composition.** When every summary that `summ` holds is accepted by the rule that reads
`summ` itself, each says what runs do: every run of the function that completed, at any depth,
and was handed a real error, logged it, or handed it to a call whose callee does, on every run
of lower depth. A summary built from sound summaries is sound: the rule reads the callees from
`summ`. -/
theorem Sys.logs_sound (S : Sys) (hwf : S.WF) (hcs : S.carriesSoundB = true)
    (summ : Nat → Nat → Bool) (hpost : ∀ g j, summ g j = true → S.F summ g j = true) :
    ∀ (d g j : Nat) (fn : Fn) (p : ValId), S[g]? = some fn → fn.inputs[j]? = some p →
      summ g j = true → ∀ τ, fn.prog.DoneS d τ → fn.prog.AvoidsNil p τ → S.LogsDeep d g p τ := by
  intro d
  induction d with
  | zero =>
    intro g j fn p hg hj hs τ ⟨hτ, ⟨r, blk, x, hr, hb, ht⟩, hcalls⟩ hnil
    have hF := hpost g j hs
    replace hF := S.F_carries hcs hg hj hF
    obtain ⟨hw, hfw⟩ := hwf.prog g fn hg
    rcases logsSys_paths hw hfw (hwf.input g fn j p hg hj) hF hτ hnil hr ⟨blk, x, hb, ht⟩ with
      hl | ⟨ρ, q, blk', i, h, args, k, a, hsuf, hq, hb', hi, hc, -⟩
    · exact ⟨fn, hg, hl⟩
    · exfalso
      obtain ⟨A, rfl⟩ := hsuf
      have := hcalls rfl q blk' i (List.mem_append_right _ (List.mem_of_mem_head? hq)) hb' hi
      rw [Instr.callOf_isCall hc] at this
      exact absurd this (by decide)
  | succ d ih =>
    intro g j fn p hg hj hs τ ⟨hτ, ⟨r, blk, x, hr, hb, ht⟩, _⟩ hnil
    have hF := hpost g j hs
    replace hF := S.F_carries hcs hg hj hF
    obtain ⟨hw, hfw⟩ := hwf.prog g fn hg
    rcases logsSys_paths hw hfw (hwf.input g fn j p hg hj) hF hτ hnil hr ⟨blk, x, hb, ht⟩ with
      hl | ⟨ρ, q, blk', i, h, args, k, a, hsuf, hq, hb', hi, hc, ha, hk, hv⟩
    · exact ⟨fn, hg, Or.inl hl⟩
    · obtain ⟨fh, p', hfh, hp'⟩ := S.F_valid (hpost h k hk)
      refine ⟨fn, hg, Or.inr ⟨ρ, q, blk', i, h, args, k, a, p', hsuf, hq, hb', hi, hc, ha, hv,
        by simp [hfh, hp'], ?_⟩⟩
      rintro σ ⟨f, hf, hσ, hn⟩
      rw [hfh] at hf
      cases hf
      exact ih h k fh p' hfh hp' hk σ hσ hn

/-! ## The order the analyzer meets the functions in

`checker.summary` stores the entry of a function before it fills it in (`internal/summary.go`,
`c.summaries[fn] = s`), and asks for the summary of each callee the scan of its body meets
(`calleeSummary`). A callee that is being summarized, which is every function on the way
down to this call, has an entry that logs nothing yet. So what a function reads of a callee
is the callee's summary when that is complete, and nothing when it is on the way down. -/

/-- The summaries that are complete, by function. An entry is stored once and never changes. -/
abbrev Memo := List (Nat × List Bool)

def Memo.get? (m : Memo) (g : Nat) : Option (List Bool) := (m.find? (·.1 == g)).map (·.2)

/-- Whether input `k` of `g` is logged, by a complete summary: nothing for a function that is not
complete (`logs: make([]bool, len(ins))` before the scan fills it). -/
def Memo.logs (m : Memo) (g k : Nat) : Bool :=
  match m.get? g with
  | some l => l.getD k false
  | none => false

def Memo.add (m : Memo) (g : Nat) (l : List Bool) : Memo :=
  if (m.get? g).isSome then m else m ++ [(g, l)]

/-- `checker.summary` for `logs`. `stack` holds the functions being summarized. `fuel` bounds the
depth: it is more than the number of functions, which is as deep as the stack gets. -/
def Sys.summarize (S : Sys) : Nat → List Nat → Memo → Nat → Memo
  | 0, _, m, _ => m
  | fuel + 1, stack, m, g =>
    if (m.get? g).isSome || stack.contains g then m
    else
      match S[g]? with
      | none => m
      | some fn =>
        let m1 := fn.asks.foldl (fun m h => S.summarize fuel (g :: stack) m h) m
        m1.add g ((List.range fn.inputs.length).map fun j => S.F m1.logs g j)

/-- `Run`: `c.summary(fn)` for each function of the package, in the order of `order`. -/
def Sys.analyze (S : Sys) (order : List Nat) : Memo :=
  order.foldl (fun m g => S.summarize (S.length + 1) [] m g) []

/-- The package in source order. -/
def Sys.analyzeAll (S : Sys) : Memo := S.analyze (List.range S.length)

/-- `m'` has every entry that `m` has. -/
def Memo.Le (m m' : Memo) : Prop := ∀ g l, m.get? g = some l → m'.get? g = some l

theorem Memo.Le.refl (m : Memo) : m.Le m := fun _ _ h => h

theorem Memo.Le.trans {a b c : Memo} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  fun g l h => h2 g l (h1 g l h)

theorem Memo.getOpt_append_some {m : Memo} {x : Nat × List Bool} {g : Nat} {l : List Bool}
    (h : m.get? g = some l) : (m ++ [x]).get? g = some l := by
  unfold Memo.get? at h ⊢
  cases hf : m.find? (·.1 == g) with
  | none => simp [hf] at h
  | some e =>
    rw [hf] at h
    simp [List.find?_append, hf, h]

theorem Memo.add_le (m : Memo) (g : Nat) (l : List Bool) : m.Le (m.add g l) := by
  intro g' l' h
  unfold Memo.add
  split
  · exact h
  · exact Memo.getOpt_append_some h

/-- A new entry is the one that was added. -/
theorem Memo.getOpt_add {m : Memo} {g g' : Nat} {l l' : List Bool}
    (h : (m.add g l).get? g' = some l') : m.get? g' = some l' ∨ (g' = g ∧ l' = l) := by
  unfold Memo.add at h
  split at h
  · exact Or.inl h
  · rename_i hn
    cases hm : m.get? g' with
    | some l'' =>
      left
      have := Memo.getOpt_append_some (x := (g, l)) hm
      rw [this] at h
      exact (Option.some.inj h).symm ▸ rfl
    | none =>
      right
      unfold Memo.get? at h hm
      have hnone : m.find? (·.1 == g') = none := by
        cases hh : m.find? (·.1 == g') with
        | none => rfl
        | some e => simp [hh] at hm
      simp only [List.find?_append, hnone, Option.none_or] at h
      by_cases hg : g = g'
      · subst hg
        simp at h
        exact ⟨rfl, h.symm⟩
      · have hne : (g == g') = false := by simpa using hg
        simp [List.find?, hne] at h

theorem Memo.logs_mono {m m' : Memo} (h : m.Le m') : ViewLe m.logs m'.logs := by
  intro g k hk
  unfold Memo.logs at hk ⊢
  cases hg : m.get? g with
  | none => simp [hg] at hk
  | some l =>
    rw [h g l hg]
    simpa [hg] using hk

theorem Sys.summarize_le (S : Sys) : ∀ (fuel : Nat) (stack : List Nat) (m : Memo) (g : Nat),
    m.Le (S.summarize fuel stack m g) := by
  intro fuel
  induction fuel with
  | zero => intro stack m g; exact Memo.Le.refl m
  | succ fuel ih =>
    intro stack m g
    unfold Sys.summarize
    split
    · exact Memo.Le.refl m
    · cases hg : S[g]? with
      | none => exact Memo.Le.refl m
      | some fn =>
        simp only
        have hfold : ∀ (l : List Nat) (m : Memo),
            m.Le (l.foldl (fun m h => S.summarize fuel (g :: stack) m h) m) := by
          intro l
          induction l with
          | nil => intro m; exact Memo.Le.refl m
          | cons h t iht => intro m; exact (ih _ m h).trans (iht _)
        exact (hfold fn.asks m).trans (Memo.add_le _ _ _)

/-- Every summary that is complete is accepted by the rule that reads the complete summaries. -/
def Sys.Post (S : Sys) (m : Memo) : Prop :=
  ∀ g l j, m.get? g = some l → l[j]? = some true → S.F m.logs g j = true

theorem Sys.Post.mono (S : Sys) {m m' : Memo} (hp : S.Post m) (h : m.Le m') :
    ∀ g l j, m.get? g = some l → l[j]? = some true → S.F m'.logs g j = true :=
  fun g l j hg hj => S.F_mono (Memo.logs_mono h) (hp g l j hg hj)

theorem Sys.summarize_post (S : Sys) : ∀ (fuel : Nat) (stack : List Nat) (m : Memo) (g : Nat),
    S.Post m → S.Post (S.summarize fuel stack m g) := by
  intro fuel
  induction fuel with
  | zero => intro stack m g hp; exact hp
  | succ fuel ih =>
    intro stack m g hp
    unfold Sys.summarize
    split
    · exact hp
    · cases hg : S[g]? with
      | none => exact hp
      | some fn =>
        simp only
        have hfold : ∀ (l : List Nat) (m : Memo), S.Post m →
            S.Post (l.foldl (fun m h => S.summarize fuel (g :: stack) m h) m) := by
          intro l
          induction l with
          | nil => intro m hp; exact hp
          | cons h t iht => intro m hp; exact iht _ (ih _ m h hp)
        have hle : ∀ (l : List Nat) (m : Memo),
            m.Le (l.foldl (fun m h => S.summarize fuel (g :: stack) m h) m) := by
          intro l
          induction l with
          | nil => intro m; exact Memo.Le.refl m
          | cons h t iht => intro m; exact (S.summarize_le fuel _ m h).trans (iht _)
        obtain ⟨m1, hm1⟩ : ∃ m1, m1 = fn.asks.foldl (fun m h => S.summarize fuel (g :: stack) m h) m :=
          ⟨_, rfl⟩
        rw [← hm1]
        have hp1 : S.Post m1 := hm1 ▸ hfold fn.asks m hp
        intro g' l' j hget hj
        rcases Memo.getOpt_add hget with h1 | ⟨rfl, rfl⟩
        · exact S.F_mono (Memo.logs_mono (Memo.add_le m1 _ _)) (hp1 g' l' j h1 hj)
        · -- the entry that was added: the rule read the summaries of `m1`
          have hj' : S.F m1.logs g' j = true := by
            rw [List.getElem?_map] at hj
            by_cases hjn : j < fn.inputs.length
            · rw [List.getElem?_range hjn] at hj
              simpa using hj
            · rw [List.getElem?_eq_none (by simpa using hjn)] at hj
              simp at hj
          exact S.F_mono (Memo.logs_mono (Memo.add_le m1 _ _)) hj'

theorem Sys.analyze_post (S : Sys) (order : List Nat) : S.Post (S.analyze order) := by
  unfold Sys.analyze
  have : ∀ (l : List Nat) (m : Memo), S.Post m →
      S.Post (l.foldl (fun m g => S.summarize (S.length + 1) [] m g) m) := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons g t ih => intro m hm; exact ih _ (S.summarize_post _ _ m g hm)
  exact this order [] (by intro g l j h; simp [Memo.get?] at h)

theorem Memo.logs_spec {m : Memo} {g j : Nat} (h : m.logs g j = true) :
    ∃ l, m.get? g = some l ∧ l[j]? = some true := by
  unfold Memo.logs at h
  cases hg : m.get? g with
  | none => simp [hg] at h
  | some l =>
    refine ⟨l, rfl, ?_⟩
    simp only [hg, List.getD_eq_getElem?_getD] at h
    cases hl : l[j]? with
    | none => simp [hl] at h
    | some b => simpa [hl] using h

/-- **A summary that the analyzer stores is sound, whatever order the functions are met in.** -/
theorem Sys.analyze_sound (S : Sys) (hwf : S.WF) (hcs : S.carriesSoundB = true) (order : List Nat) :
    ∀ (d g j : Nat) (fn : Fn) (p : ValId), S[g]? = some fn → fn.inputs[j]? = some p →
      (S.analyze order).logs g j = true → ∀ τ, fn.prog.DoneS d τ → fn.prog.AvoidsNil p τ →
      S.LogsDeep d g p τ :=
  S.logs_sound hwf hcs (S.analyze order).logs fun g j hj => by
    obtain ⟨l, hl, hjl⟩ := Memo.logs_spec hj
    exact S.analyze_post order g l j hl hjl

/-- `p` is a call of the entry block. -/
def Prog.isInputB (P : Prog) (p : ValId) : Bool :=
  match P.block? 0 with
  | some blk => blk.callDsts.contains p
  | none => false

theorem Prog.isInputB_sound (h : P.isInputB p = true) : P.IsInput p := by
  unfold Prog.isInputB at h
  cases hb : P.block? 0 with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, List.contains_iff_mem] at h
    exact ⟨blk, hb, h⟩

/-- The calls of a function match the system: a call of another function hands as many arguments
as that function has inputs, a call of the function itself is in a function with one input, and
`asks` names every callee. -/
def Fn.callsOk (S : Sys) (fn : Fn) : Bool :=
  fn.prog.blocks.all fun blk => blk.body.all fun i =>
    match i with
    | .callFn h args _ => (S[h]?).any (fun f => f.inputs.length == args.length) && fn.asks.contains h
    | .callSelf _ => fn.inputs.length == 1
    | _ => true

def Sys.wfB (S : Sys) : Bool :=
  S.all fun fn =>
    fn.prog.wfB && fn.prog.forwardB && fn.inputs.all fn.prog.isInputB && fn.callsOk S &&
      fn.prog.defOrderB

theorem Sys.wfB_sound {S : Sys} (h : S.wfB = true) : S.WF := by
  unfold Sys.wfB at h
  have hall : ∀ fn, fn ∈ S → fn.prog.wfB = true ∧ fn.prog.forwardB = true ∧
      fn.inputs.all fn.prog.isInputB = true ∧ fn.prog.defOrderB = true := by
    intro fn hfn
    have := (List.all_eq_true.mp h) fn hfn
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g fn hg
    obtain ⟨h1, h2, -, -⟩ := hall fn (List.mem_of_getElem? hg)
    exact ⟨ErrLogReturn.wfB_sound h1, Prog.forwardB_sound h2⟩
  · intro g fn j p hg hj
    obtain ⟨-, -, h3, -⟩ := hall fn (List.mem_of_getElem? hg)
    exact Prog.isInputB_sound ((List.all_eq_true.mp h3) p (List.mem_of_getElem? hj))
  · intro g fn hg
    exact Prog.defOrderB_sound (hall fn (List.mem_of_getElem? hg)).2.2.2

/-! ## What the rejected rules say

Each is the rule of `analyze` with one choice changed, in the view of the summaries that the
analyzer stored, so that a differential test can count the programs where a rejected rule and the
analyzer's rule part (the floors), as `MustLog.lean` does for one function. -/

/-- Without the nil edge of the input (`summaryNilEdge` finding none). -/
def Sys.noNilLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.logsSys g v (S.carriesOf P p) fun _ _ => false

/-- With the side where the input is not nil for the nil edge. -/
def Sys.nonNilLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.logsSys g v (S.carriesOf P p) (P.nonNilEdge p)

/-- With a merge that counts for the input when any edge of it does. -/
def Sys.mergeAnyLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.logsSys g v (P.mayCarries p (P.n + 1)) (P.nilEdge p)

/-- With a log on some path to a return, not on every path to each. -/
def Sys.mayLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p =>
    P.returnBlocks.any fun r => P.somePath (P.genSys g v (S.carriesOf P p)) P.n r

/-- `flows` with a merge read as the must rule reads it: an input reaches a φ-node only when it
reaches every edge. -/
def Sys.mergeAllFlows (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.retAny (P.carriesCall v p (P.allDefs.length + 1))

/-- With a call result read as carrying nothing: `carries`, the reading of `logs_sound`. -/
def Sys.noResultLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p => P.logsSys g v (P.carries p (P.n + 1)) (P.nilEdge p)

/-- The rule for `mustFlows` that lets a return of nil off only where it is reached through the
nil edge of the input (`summaryNilEdge`), which the analyzer had (`opaqueNilWrap_logs`, #62). -/
def Sys.GMustGuard (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p =>
    P.returnBlocks.all fun r =>
      (P.returns [r]).any (P.carriesCall v p (P.allDefs.length + 1)) ||
        P.allPaths (P.nilEdge p) (fun _ => false) P.n r

/-- `mustFlowsAll` by `GMustGuard`. -/
def Sys.mustFlowsGuard (S : Sys) (g j : Nat) : Bool :=
  S.flowsAll g j && (Table.iter (S.stepBy S.GMustGuard) (S.inputCount + 1) (S.fill true)).get g j

/-- The summary with a logged call result read through `mustFlowsGuard`, as the greatest table
that the rule keeps, found from "everything is logged". A run hands each input a new error, so it
never takes the nil edge of one, and a return of nil that a run takes elsewhere returns no input:
where the analyzer says a helper logs an input and a run does not, the oracle tells this reading
apart from a wrong one by whether it says the helper logs it too. The tables it reads are found
once. -/
def Sys.guardLogs (S : Sys) : Table :=
  let flows := Table.iter (S.stepBy S.G) (S.inputCount + 1) (S.fill false)
  let guard := Table.iter (S.stepBy S.GMustGuard) (S.inputCount + 1) (S.fill true)
  let must : Nat → Nat → Bool := fun h k => flows.get h k && guard.get h k
  Table.iter (S.stepBy fun v g j => S.byInput g j fun P p =>
      P.logsSys g v (P.carriesCall must p (P.allDefs.length + 1)) (P.nilEdge p))
    (S.inputCount + 1) (S.fill true)

/-- With a logged call result read through the callees' `flows`, a may-flow, which the analyzer
had (`pick_unsound`, #62). -/
def Sys.mayResultLogs (S : Sys) (v : Nat → Nat → Bool) (g j : Nat) : Bool :=
  S.byInput g j fun P p =>
    P.logsSys g v (P.carriesCall S.flowsAll p (P.allDefs.length + 1)) (P.nilEdge p)

/-- The summary that assumes what it builds: the greatest summary that the rule accepts when it
reads that summary, found by repeating the rule from "everything is logged" as often as there
are inputs. A function that is not in the system, and an input it does not have, are not
logged. -/
def Sys.opt (S : Sys) (g j : Nat) : Bool :=
  (Table.iter (S.stepBy S.F) (S.inputCount + 1) (S.fill true)).get g j &&
    (S[g]?.bind fun fn => fn.inputs[j]?).isSome

/-- The summary `opt` is accepted by the rule that reads it, for every input that exists. -/
def Sys.optFixB (S : Sys) : Bool :=
  (List.range S.length).all fun g =>
    (List.range ((S[g]?.map fun fn => fn.inputs.length).getD 0)).all fun j =>
      S.opt g j == S.F S.opt g j

theorem Sys.opt_valid (S : Sys) {g j : Nat} (h : S.opt g j = true) :
    ∃ fn p, S[g]? = some fn ∧ fn.inputs[j]? = some p := by
  unfold Sys.opt at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hg : S[g]? with
  | none => simp [hg] at h
  | some fn =>
    cases hj : fn.inputs[j]? with
    | none => simp [hg, hj] at h
    | some p => exact ⟨fn, p, rfl, hj⟩

theorem Sys.opt_post (S : Sys) (hfix : S.optFixB = true) :
    ∀ g j, S.opt g j = true → S.F S.opt g j = true := by
  intro g j h
  obtain ⟨fn, p, hg, hj⟩ := S.opt_valid h
  have hgn : g < S.length := (List.getElem?_eq_some_iff.mp hg).1
  have hjn : j < fn.inputs.length := (List.getElem?_eq_some_iff.mp hj).1
  have := (List.all_eq_true.mp ((List.all_eq_true.mp hfix) g (List.mem_range.mpr hgn)))
    j (List.mem_range.mpr (by simpa [hg] using hjn))
  rw [← beq_iff_eq.mp this]
  exact h

/-- The summary that assumes what it builds is sound when the rule accepts it, which `optFixB`
checks. -/
theorem Sys.opt_sound (S : Sys) (hwf : S.WF) (hcs : S.carriesSoundB = true) (hfix : S.optFixB = true) :
    ∀ (d g j : Nat) (fn : Fn) (p : ValId), S[g]? = some fn → fn.inputs[j]? = some p →
      S.opt g j = true → ∀ τ, fn.prog.DoneS d τ → fn.prog.AvoidsNil p τ → S.LogsDeep d g p τ :=
  S.logs_sound hwf hcs S.opt (S.opt_post hfix)

/-- The first check of a function that fails, in words, for the model's program to print. -/
def Fn.wfError (S : Sys) (fn : Fn) : Option String :=
  match fn.prog.wfError with
  | some why => some why
  | none =>
    if !fn.prog.forwardB then some "the function has a cycle of its own"
    else if !fn.inputs.all fn.prog.isInputB then some "an input is not a call of the entry block"
    else if !fn.callsOk S then
      some "a call hands the wrong number of arguments, or its callee is not in asks"
    else if !fn.prog.defOrderB then some "an operand is not defined before its user"
    else none

/-! ## Worlds

The functions below are the ones the theorems are about, as `MustLog.lean` has `someWorld` and
`selfWorld`. -/

/-- A helper that logs its input. -/
def logsF : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1, .log 1], term := .ret none } ] }
  inputs := [1]
  asks := []

/-- A helper that logs by calling the one above:

    func g(p error) { h(p) } -/
def callsF : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1, .callFn 0 [1] none], term := .ret none } ] }
  inputs := [1]
  asks := [0]

def composeWorld : Sys := [logsF, callsF]

theorem composeWorld_wf : composeWorld.wfB = true := by decide

/-- The state of `composeWorld` that the analyzer stores. -/
theorem composeWorld_memo : composeWorld.analyzeAll = [(0, [true]), (1, [true])] := by decide

/-- **A call to a helper counts.** `g` has no log call of its own, and its summary says it
logs `p`, since the helper it calls does. The summary is sound for every run (`analyze_sound`),
and the run of `g` that has no log call of its own is still said to log: through its call. -/
theorem compose_logs :
    composeWorld.wfB = true ∧ composeWorld.analyzeAll.logs 0 0 = true ∧
    composeWorld.analyzeAll.logs 1 0 = true ∧
    (∀ d τ, callsF.prog.DoneS d τ → callsF.prog.AvoidsNil 1 τ → composeWorld.LogsDeep d 1 1 τ) ∧
    (callsF.prog.DoneS 1 [0] ∧ ¬ callsF.prog.Logged [0] 1 ∧ composeWorld.LogsDeep 1 1 1 [0]) := by
  have hwf := Sys.wfB_sound composeWorld_wf
  have hsound := fun d τ => composeWorld.analyze_sound hwf (by decide) (List.range composeWorld.length) d 1 0
    callsF 1 rfl rfl (by decide) τ
  have hdone : callsF.prog.DoneS 1 [0] :=
    ⟨Trail.entry, ⟨0, _, none, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
  have hnil : callsF.prog.AvoidsNil 1 [0] := trivial
  refine ⟨composeWorld_wf, by decide, by decide, fun d τ hd hn => hsound d τ hd hn,
    hdone, ?_, hsound 1 [0] hdone hnil⟩
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl <;> simp at hq <;> subst hq <;> simp [callsF, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- Two helpers that call each other, with the log on a base case of the first:

    func f0(p error) { if base() { log(p); return }; f1(p) }
    func f1(p error) { f0(p) } -/
def mutualF0 : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [.log 1], term := .ret none },
    { phis := [], body := [.callFn 1 [1] none], term := .ret none } ] }
  inputs := [1]
  asks := [1]

def mutualF1 : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1, .callFn 0 [1] none], term := .ret none } ] }
  inputs := [1]
  asks := [0]

def mutualWorld : Sys := [mutualF0, mutualF1]

theorem mutualWorld_wf : mutualWorld.wfB = true := by decide

/-- The summary that every input of the two helpers is logged. -/
def mutualOpt (g j : Nat) : Bool := decide (g < 2 ∧ j < 1)

theorem mutualOpt_post : ∀ g j, mutualOpt g j = true → mutualWorld.F mutualOpt g j = true := by
  intro g j h
  simp only [mutualOpt, decide_eq_true_eq] at h
  obtain ⟨hg, hj⟩ := h
  have : j = 0 := by omega
  subst this
  match g, hg with
  | 0, _ => decide
  | 1, _ => decide

/-- The run of `f0` that goes to the call, and not to the log, does not log `p`. -/
theorem mutualF0_unlogged : ¬ mutualF0.prog.Logged [2, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl <;> simp at hq <;> subst hq <;> simp [mutualF0, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- **Mutual recursion is a miss.** Each helper logs `p` on every run that returns, at any depth
(`logs_sound` for the summary `mutualOpt`, which the rule accepts), and the run of `f0` that
takes the call logs it only through `f1`. The analyzer says neither logs. -/
theorem mutual_miss :
    mutualWorld.wfB = true ∧ mutualWorld.analyzeAll.logs 0 0 = false ∧
    mutualWorld.analyzeAll.logs 1 0 = false ∧ mutualWorld.F mutualOpt 0 0 = true ∧
    mutualWorld.F mutualOpt 1 0 = true ∧
    (∀ d τ, mutualF0.prog.DoneS d τ → mutualF0.prog.AvoidsNil 1 τ → mutualWorld.LogsDeep d 0 1 τ) ∧
    (mutualF0.prog.DoneS 1 [2, 0] ∧ ¬ mutualF0.prog.Logged [2, 0] 1) := by
  have hwf := Sys.wfB_sound mutualWorld_wf
  refine ⟨mutualWorld_wf, by decide, by decide, by decide, by decide, ?_,
    ⟨Trail.step Trail.entry (by decide), ⟨2, _, none, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩,
    mutualF0_unlogged⟩
  intro d τ hd hn
  exact mutualWorld.logs_sound hwf (by decide) mutualOpt mutualOpt_post d 0 0 mutualF0 1 rfl rfl (by decide)
    τ hd hn

/-- Two helpers that call each other, where the second logs:

    func f0(p error) { f1(p) }
    func f1(p error) { log(p); f0(p) } -/
def orderF0 : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1, .callFn 1 [1] none], term := .ret none } ] }
  inputs := [1]
  asks := [1]

def orderF1 : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1, .log 1, .callFn 0 [1] none], term := .ret none } ] }
  inputs := [1]
  asks := [0]

def orderWorld : Sys := [orderF0, orderF1]

theorem orderWorld_wf : orderWorld.wfB = true := by decide

/-- **What the analyzer stores depends on the order of the functions.** When `f0` is met first,
it asks for `f1`, which reads `f0`'s summary while it is being built, and says `f1` logs (it logs
on its own). Then `f0` reads that. When `f1` is met first, it asks for `f0`, which reads `f1`'s
summary while it is being built, and stores that `f0` logs nothing. Both are sound
(`analyze_sound`); the second is the miss. -/
theorem order_matters :
    orderWorld.wfB = true ∧ (orderWorld.analyze [0, 1]).logs 0 0 = true ∧
    (orderWorld.analyze [1, 0]).logs 0 0 = false ∧
    (orderWorld.analyze [0, 1]).logs 1 0 = true ∧ (orderWorld.analyze [1, 0]).logs 1 0 = true := by
  refine ⟨orderWorld_wf, ?_, ?_, ?_, ?_⟩ <;> decide

end ErrLogReturn
