import ErrLogReturn.Sound

/-!
# What a helper logs

`summaryLogs` (`internal/summary.go`) says that input `p` of a function is logged when
every path that returns logs it. It is a forward must-analysis over the blocks: the set a
block starts with is the intersection over its predecessors, and a log call adds the inputs
that its argument carries on every edge of a merge (`walkerMustInputs`). An edge on which the
input is known to be nil counts as having logged it, since a nil error is not a failure to
log (`summaryNilEdge`). A caller that passes an error to such a helper and returns it is
reported, so the report is only right if the helper logged that error on every run that it
was handed a non-nil error on (`mustLogs_sound`).

An input of the model is a call in the entry block: the error the caller handed in. A call of
the function itself (`Instr.callSelf`) is the recursion of the former `must_log` spec: the
analyzer stores a summary before it fills it in, so a recursive call reads one that says
nothing yet, and counts for nothing (`genBy`, `recursive_miss`). What stays outside the
model, and with it outside the proofs here, is a call to another function: step 5 of the
roadmap.

On a graph with no cycle the greatest fixpoint that the analyzer iterates to is what the
recursion over the blocks computes, so the functions here recurse. A graph with a cycle is
outside this file: its theorems assume `Forward`, that every edge goes to a later block, and
the loops of the model are not in the summary yet.
-/

namespace ErrLogReturn

variable {P : Prog}

/-- Every edge goes to a later block: the programs with no cycle, which this file covers. -/
def Prog.Forward (P : Prog) : Prop := ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n

/-- `Forward`, decided. -/
def Prog.forwardB (P : Prog) : Bool :=
  (List.range P.n).all fun p => (P.succs p).all fun t => decide (p < t) && decide (t < P.n)

theorem Prog.forwardB_sound (h : P.forwardB = true) : P.Forward := by
  intro p t ht
  by_cases hp : p < P.n
  · have := (List.all_eq_true.mp h) p (List.mem_range.mpr hp)
    have := (List.all_eq_true.mp this) t ht
    simpa using this
  · rw [succs_of_not_lt hp] at ht; simp at ht

/-- `x` carries `p` when it is `p`, or a φ-node and every edge of it carries `p`
(`walker.meet`: a merge carries what all of its edges carry). -/
def Prog.carries (P : Prog) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      match P.phiAny x with
      | some φ => !φ.edges.isEmpty && φ.edges.all fun e => P.carries p n e.2
      | none => false

/-- The rejected rule for a merge: it carries `p` when any edge carries it. -/
def Prog.mayCarries (P : Prog) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      match P.phiAny x with
      | some φ => φ.edges.any fun e => P.mayCarries p n e.2
      | none => false

/-- Block `b` has a log call whose argument `carries` the input. A call of the function itself
counts only when `self` is set: the analyzer's rule leaves it out (`genBy false`). A call of
another function counts for nothing here, which is the summary of a callee that is not known;
`Sys.lean` reads the summaries of the callees. -/
def Prog.genBy (P : Prog) (self : Bool) (carries : ValId → Bool) (b : BlockId) : Bool :=
  match P.block? b with
  | none => false
  | some blk =>
    blk.body.any fun i =>
      match i with
      | .log a => carries a
      | .callSelf a => self && carries a
      | .callFn _ _ _ => false
      | .call _ => false

/-- The edge from `q` to `t` is the nil edge of input `p`: `q` branches on `p == nil` (or
`p != nil`), and `t` is the side where `p` is nil (`summaryNilEdge`). -/
def Prog.nilEdge (P : Prog) (p : ValId) (q t : BlockId) : Bool :=
  match P.block? q with
  | some { term := .branch y n, cond := .nilTest x yesIsNil, .. } =>
    x == p && t == (if yesIsNil then y else n)
  | _ => false

/-- The rejected rule for the nil edge: the side where `p` is not nil. -/
def Prog.nonNilEdge (P : Prog) (p : ValId) (q t : BlockId) : Bool :=
  match P.block? q with
  | some { term := .branch y n, cond := .nilTest x yesIsNil, .. } =>
    x == p && t == (if yesIsNil then n else y)
  | _ => false

/-- `gen` holds in a block on every path to `b`: the blocks before it all have it, or the edge
into `b` is a nil edge (`nil`), or `b` itself has it. The entry has nothing before it
(`summaryLogs`, the loop over `fn.Blocks`). -/
def Prog.allPaths (P : Prog) (nil : BlockId → BlockId → Bool) (gen : BlockId → Bool) :
    Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (!(P.preds b).isEmpty && (P.preds b).all fun q => nil q b || P.allPaths nil gen f q)

/-- `gen` holds in a block on some path to `b`: the rejected may rule. -/
def Prog.somePath (P : Prog) (gen : BlockId → Bool) : Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (P.preds b).any fun q => P.somePath gen f q

def Prog.returnBlocks (P : Prog) : List BlockId :=
  (List.range P.n).filter fun b =>
    match P.block? b with
    | some { term := .ret _, .. } => true
    | _ => false

/-- A summary's `logs` for one input, with the rule's three choices: what a merge carries
(`carries`), whether a call of the function itself counts (`self`), and which edges are nil
edges (`nil`). Every return block has logged it on every path to it. A function with no return
logs nothing. -/
def Prog.logsBy (P : Prog) (self : Bool) (carries : ValId → Bool) (nil : BlockId → BlockId → Bool) :
    Bool :=
  !P.returnBlocks.isEmpty &&
    P.returnBlocks.all fun r => P.allPaths nil (P.genBy self carries) P.n r

/-- The summary's `logs` for input `p`. -/
def Prog.mustLogs (P : Prog) (p : ValId) : Bool :=
  P.logsBy false (P.carries p (P.n + 1)) (P.nilEdge p)

/-- The rejected may rule: a helper logs `p` when some path logs it. -/
def Prog.mayLogs (P : Prog) (p : ValId) : Bool :=
  P.returnBlocks.any fun r => P.somePath (P.genBy false (P.carries p (P.n + 1))) P.n r

/-- The rejected rule for a merge (the `Merged` shape of the former `must_log` spec): a merge counts as
`p` when any edge is. -/
def Prog.mayMergeLogs (P : Prog) (p : ValId) : Bool :=
  P.logsBy false (P.mayCarries p (P.n + 1)) (P.nilEdge p)

/-- The summary without the nil edge: what `mustLogs` would say if `summaryNilEdge` found
none. -/
def Prog.mustLogsNoNil (P : Prog) (p : ValId) : Bool :=
  P.logsBy false (P.carries p (P.n + 1)) fun _ _ => false

/-- The rejected rule that takes the side where `p` is not nil for the nil edge. -/
def Prog.mustLogsNonNil (P : Prog) (p : ValId) : Bool :=
  P.logsBy false (P.carries p (P.n + 1)) (P.nonNilEdge p)

/-- What the summary would say if a call of the function itself logged what the function
logs: the rule that assumes the summary being built. It is sound (`mustLogsOpt_sound`), and the
analyzer's rule, which assumes nothing, is below it. -/
def Prog.mustLogsOpt (P : Prog) (p : ValId) : Bool :=
  P.logsBy true (P.carries p (P.n + 1)) (P.nilEdge p)

/-! ## What a run logged -/

/-- The input `p`: a call of the entry block. -/
def Prog.IsInput (P : Prog) (p : ValId) : Prop :=
  ∃ blk, P.block? 0 = some blk ∧ p ∈ blk.callDsts

/-- The run `τ` logged `p`: at some block that it entered, a log call read the error
that `p` is. `ρ` is the run at the moment it entered that block. -/
def Prog.Logged (P : Prog) (τ : List BlockId) (p : ValId) : Prop :=
  ∃ ρ q blk a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧
    Instr.log a ∈ blk.body ∧ P.val ρ a = some (p, 0)

/-- The run `τ` handed `p` to a call of the function itself, at some block that it entered. -/
def Prog.CallSelfPass (P : Prog) (τ : List BlockId) (p : ValId) : Prop :=
  ∃ ρ q blk a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧
    Instr.callSelf a ∈ blk.body ∧ P.val ρ a = some (p, 0)

/-- The input `p` is not nil on the run `τ`: no step of it takes the nil edge of `p`. A
branch on whether `p` is nil goes to the nil side only for a nil `p`, so a run that the caller
made with a real error never takes it. -/
def Prog.AvoidsNil (P : Prog) (p : ValId) : List BlockId → Prop
  | t :: q :: τ => P.nilEdge p q t = false ∧ P.AvoidsNil p (q :: τ)
  | _ => True

/-- An input is itself on every run. -/
theorem val_input (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p)
    {τ : List BlockId} (hτ : Trail P τ) : P.val τ p = some (p, 0) := by
  induction hτ with
  | entry => obtain ⟨blk, hb, hc⟩ := hp; exact val_call hb hc
  | @step q t τ h hs ih =>
    obtain ⟨hlt, htn⟩ := hfw q t hs
    obtain ⟨blk, hb⟩ := block_of_lt htn
    obtain ⟨blk0, hb0, hc0⟩ := hp
    have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le q) hlt)
    have hnd : p ∉ blk.defs := fun hd => hne (hwf.unique t 0 blk blk0 p hb hb0 hd
      (Block.mem_defs_call hc0))
    have hcall : p ∉ blk.callDsts := fun hc => hnd (Block.mem_defs_call hc)
    have hf : blk.phis.find? (·.dst == p) = none := by
      cases hf : blk.phis.find? (·.dst == p) with
      | none => rfl
      | some φ =>
        exfalso
        apply hnd
        have := Block.mem_defs_phi (List.mem_of_find?_eq_some hf)
        simpa using (by simpa using List.find?_some hf : φ.dst = p) ▸ this
    rw [val_other hb hcall hf]
    exact ih

theorem phiAny_phiOf {x : ValId} {φ : Phi} (h : P.phiAny x = some φ) :
    ∃ t, P.phiOf t x = some φ := by
  unfold Prog.phiAny at h
  obtain ⟨blk, hm, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨t, by simp [Prog.phiOf, Prog.block?, ht, hf]⟩

/-- A value that carries the input is the input, wherever it has a value. -/
theorem carries_val (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) :
    ∀ (n : Nat) (x : ValId), P.carries p n x = true → ∀ τ, Trail P τ →
      P.val τ x ≠ none → P.val τ x = some (p, 0) := by
  intro n
  induction n with
  | zero => intro x h; simp [Prog.carries] at h
  | succ n ih =>
    intro x h
    simp only [Prog.carries, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · intro τ hτ _; exact val_input hwf hfw hp hτ
    · cases hφ : P.phiAny x with
      | none => simp [hφ] at h
      | some φ =>
        have hall : ∀ e ∈ φ.edges, P.carries p n e.2 = true := by
          simp only [hφ, Bool.and_eq_true, List.all_eq_true] at h
          exact h.2
        obtain ⟨t, ht⟩ := phiAny_phiOf hφ
        obtain ⟨blkt, hbt, hmt, hdt⟩ := phiOf_mem ht
        intro τ
        induction τ with
        | nil => intro _ hv; exact absurd (by simp [Prog.val]) hv
        | cons q τ' ih2 =>
          intro hτ hv
          obtain ⟨blk, hb⟩ : ∃ blk, P.block? q = some blk := by
            cases hb : P.block? q with
            | none => simp [Prog.val, hb] at hv
            | some blk => exact ⟨blk, rfl⟩
          have hqt : q = t → blk = blkt := fun hq => by
            subst hq; exact Option.some.inj (hb.symm.trans hbt)
          by_cases hc : x ∈ blk.callDsts
          · exfalso
            have hq := hwf.unique q t blk blkt x hb hbt (Block.mem_defs_call hc)
              (hdt ▸ Block.mem_defs_phi hmt)
            have := hqt hq
            subst this
            exact hwf.phiNotCall q blk φ hb hmt (hdt ▸ hc)
          · cases hf : blk.phis.find? (·.dst == x) with
            | none =>
              rw [val_other hb hc hf] at hv ⊢
              cases τ' with
              | nil => exact absurd (by simp [Prog.val]) hv
              | cons p' rest => exact ih2 hτ.tail hv
            | some φ' =>
              have hdx : φ'.dst = x := by simpa using List.find?_some hf
              have hq := hwf.unique q t blk blkt x hb hbt
                (hdx ▸ Block.mem_defs_phi (List.mem_of_find?_eq_some hf))
                (hdt ▸ Block.mem_defs_phi hmt)
              have hφ' : φ' = φ := by
                have h1 : P.phiOf q x = some φ' := by simp [Prog.phiOf, hb, hf]
                rw [hq] at h1
                rw [h1] at ht
                exact Option.some.inj ht
              subst hφ'
              cases τ' with
              | nil => exact absurd (by simp [Prog.val, hb, hc, hf]) hv
              | cons p' rest =>
                rw [val_phi hb hc hf] at hv ⊢
                cases he : φ'.edge p' with
                | none => rw [he] at hv; exact absurd rfl hv
                | some e =>
                  rw [he] at hv
                  have hmem : e ∈ φ'.edges.map (·.2) := by
                    unfold Phi.edge at he
                    cases hfe : φ'.edges.find? (·.1 == p') with
                    | none => simp [hfe] at he
                    | some pr =>
                      simp only [hfe, Option.map_some, Option.some.injEq] at he
                      exact List.mem_map.mpr ⟨pr, List.mem_of_find?_eq_some hfe, he⟩
                  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hmem
                  exact ih pr.2 (hall pr hpr) (p' :: rest) hτ.tail hv

/-- If the summary says every path to `b` logs `p`, then every run that has entered `b`
and took no nil edge of `p` did, or, when calls of the function itself count (`self`), handed
`p` to one. -/
theorem allPaths_logged (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p)
    {self : Bool} :
    ∀ (f : Nat) (b : BlockId) (τ : List BlockId), Trail P (b :: τ) → P.AvoidsNil p (b :: τ) →
      (b :: τ).length ≤ f →
      P.allPaths (P.nilEdge p) (P.genBy self (P.carries p (P.n + 1))) f b = true →
      P.Logged (b :: τ) p ∨ (self = true ∧ P.CallSelfPass (b :: τ) p) := by
  intro f
  induction f with
  | zero => intro b τ _ _ hl; simp at hl
  | succ f ih =>
    intro b τ hτ hnil hl h
    simp only [Prog.allPaths, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h with hg | ⟨hne, hall⟩
    · -- the block logs it
      unfold Prog.genBy at hg
      cases hb : P.block? b with
      | none => simp [hb] at hg
      | some blk =>
        simp only [hb, List.any_eq_true] at hg
        obtain ⟨i, hi, hgi⟩ := hg
        cases i with
        | call d => simp at hgi
        | callFn g args dst => simp at hgi
        | log a =>
          have hv : P.val (b :: τ) a ≠ none := hwf.val_log hτ rfl hb hi
          exact Or.inl ⟨b :: τ, b, blk, a, List.suffix_refl _, rfl, hb, hi,
            carries_val hwf hfw hp _ a hgi _ hτ hv⟩
        | callSelf a =>
          simp only [Bool.and_eq_true] at hgi
          have hv : P.val (b :: τ) a ≠ none := hwf.val_callSelf hτ rfl hb hi
          exact Or.inr ⟨hgi.1, b :: τ, b, blk, a, List.suffix_refl _, rfl, hb, hi,
            carries_val hwf hfw hp _ a hgi.2 _ hτ hv⟩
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
        have hq : P.allPaths (P.nilEdge p) (P.genBy self (P.carries p (P.n + 1))) f q = true := by
          rcases hall q hqb with h1 | h1
          · rw [hnq] at h1; exact absurd h1 (by decide)
          · exact h1
        rcases ih q τ' hτ.tail hnil' hlq hq with
          ⟨ρ, q', blk, a, hs, hh, hb, hi, hv⟩ | ⟨hself, ρ, q', blk, a, hs, hh, hb, hi, hv⟩
        · exact Or.inl ⟨ρ, q', blk, a, hs.trans (List.suffix_cons _ _), hh, hb, hi, hv⟩
        · exact Or.inr ⟨hself, ρ, q', blk, a, hs.trans (List.suffix_cons _ _), hh, hb, hi, hv⟩

/-- A run that reaches a return that the summary covers logged the input, or handed it to a
call of the function itself when those count. -/
theorem logsBy_paths (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) {self : Bool}
    (h : P.logsBy self (P.carries p (P.n + 1)) (P.nilEdge p) = true)
    {τ : List BlockId} {r : BlockId} (hτ : Trail P τ) (hnil : P.AvoidsNil p τ) (hr : τ.head? = some r)
    (hret : ∃ blk x, P.block? r = some blk ∧ blk.term = .ret x) :
    P.Logged τ p ∨ (self = true ∧ P.CallSelfPass τ p) := by
  obtain ⟨τ', rfl⟩ := head_cons hr
  obtain ⟨blk, x, hb, ht⟩ := hret
  have hrn := Trail.lt_n hwf.nonempty hfw hτ
  have hmem : r ∈ P.returnBlocks := by
    simp only [Prog.returnBlocks, List.mem_filter, List.mem_range, hrn, true_and, hb]
    rcases blk with ⟨ph, bd, tm, cd, cs⟩
    simp only at ht
    subst ht
    rfl
  simp only [Prog.logsBy, Bool.and_eq_true, List.all_eq_true] at h
  refine allPaths_logged hwf hfw hp P.n r τ' hτ hnil ?_ (h.2 r hmem)
  have h1 := Trail.length_le (fun p t hs => (hfw p t hs).1) hτ
  have h2 : @LT.lt Nat _ r P.n := hrn
  exact Nat.le_trans h1 (Nat.succ_le_of_lt h2)

/-- **The summary is sound.** When `summaryLogs` says that a helper logs input `p`, every
run that reaches a return, and that was handed a real error (it takes no nil edge of `p`),
has logged `p` (the former `must_log` spec's `ReportMeansLogged`, for the shapes of the model:
a log in every path, a log of a merge of the input, the nil edge). -/
theorem mustLogs_sound (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) (h : P.mustLogs p = true)
    {τ : List BlockId} {r : BlockId} (hτ : Trail P τ) (hnil : P.AvoidsNil p τ) (hr : τ.head? = some r)
    (hret : ∃ blk x, P.block? r = some blk ∧ blk.term = .ret x) : P.Logged τ p := by
  rcases logsBy_paths hwf hfw hp h hτ hnil hr hret with h | ⟨h, _⟩
  · exact h
  · exact absurd h (by decide)

/-! ## The rejected rules

The may rule counts a helper that logs on some path, and the `Merged` shape of the former `must_log` spec
rejects a merge that counts when one edge carries the input. Each world
below is a helper that the rejected rule says logs `p`, and a run that returns without
logging it. The summary of the analyzer says neither of them logs. -/

/-- A log on one of two paths:

    p := call()
    if cond { log(p) }
    return p -/
def someWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [.log 1], term := .jump 3 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [], body := [], term := .ret (some 1) } ]

/-- A log of a merge, one edge of which is the input:

    p := call(); q := call()
    m := φ(p, q)
    log(m)
    return p -/
def mergeWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1, .call 2], term := .branch 1 2 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [⟨3, [(1, 1), (2, 2)]⟩], body := [.log 3], term := .ret (some 1) } ]

theorem someWorld_wf : someWorld.wfB = true := by decide
theorem mergeWorld_wf : mergeWorld.wfB = true := by decide

/-- A run of `someWorld` that returns without a log call. -/
theorem someWorld_unlogged : ¬ someWorld.Logged [3, 2, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp at hq <;> subst hq <;> simp [someWorld, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- A run of `mergeWorld` that returns, having logged the other edge of the merge. -/
theorem mergeWorld_unlogged : ¬ mergeWorld.Logged [3, 2, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, hv⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp at hq <;> subst hq <;>
    simp [mergeWorld, Prog.block?] at hb <;> subst hb <;> simp at hl <;> subst hl <;>
    revert hv <;> decide

/-- **The may rule is wrong.** It replaced the former `must_log_may` spec. A helper that logs on one path only is
said to log by the may rule, and not by the summary. On the other path it returns
without a log call: `SummarySaysLogsButHelperDidNot`. -/
theorem may_unsound :
    someWorld.wfB = true ∧ someWorld.IsInput 1 ∧ someWorld.mayLogs 1 = true ∧
    someWorld.mustLogs 1 = false ∧
    Trail someWorld [3, 2, 0] ∧ someWorld.AvoidsNil 1 [3, 2, 0] ∧ ¬ someWorld.Logged [3, 2, 0] 1 := by
  refine ⟨someWorld_wf, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, ?_, someWorld_unlogged⟩
  · exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)
  · simp [Prog.AvoidsNil, Prog.nilEdge, someWorld, Prog.block?]

/-- **The `Merged` shape: counting a merge by one edge is wrong.** The log call reads
`m`, which is `p` on one edge and `q` on the other. The summary counts it as no log of `p`;
a rule that counts one edge says `p` is logged, and the run along the other edge logs
`q`. -/
theorem merge_any_edge_unsound :
    mergeWorld.wfB = true ∧ mergeWorld.IsInput 1 ∧ mergeWorld.mayMergeLogs 1 = true ∧
    mergeWorld.mustLogs 1 = false ∧
    Trail mergeWorld [3, 2, 0] ∧ mergeWorld.AvoidsNil 1 [3, 2, 0] ∧
    ¬ mergeWorld.Logged [3, 2, 0] 1 := by
  refine ⟨mergeWorld_wf, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, ?_, mergeWorld_unlogged⟩
  · exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)
  · simp [Prog.AvoidsNil, Prog.nilEdge, mergeWorld, Prog.block?]

/-- The summary does say that a helper logs, so `mustLogs_sound` is not about nothing: both
edges of the merge that is logged carry `p`.

    p := call()
    m := φ(p, p)
    log(m)
    return p -/
def bothWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [⟨2, [(1, 1), (2, 1)]⟩], body := [.log 2], term := .ret (some 1) } ]

theorem mustLogs_nonvacuous :
    bothWorld.wfB = true ∧ bothWorld.forwardB = true ∧ bothWorld.IsInput 1 ∧
      bothWorld.mustLogs 1 = true := by
  refine ⟨by decide, by decide, ⟨_, rfl, by decide⟩, by decide⟩

/-! ## The nil edge

A helper that returns early on a nil error, and logs the other errors, logs on every run that
it was handed a real error on (`IfNonNil` of the former spec). The summary counts that
(`summaryNilEdge`): the edge to the early return is the nil edge of `p`. Without it the helper
would be one that logs on some paths only. -/

/-- The early return on nil:

    p := call()
    if p == nil { return }
    log(p)
    return -/
def nilWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2, cond := .nilTest 1 true },
    { phis := [], body := [], term := .ret none },
    { phis := [], body := [.log 1], term := .ret none } ]

/-- The same test the other way round:

    p := call()
    if p != nil { return }
    log(p)
    return

It logs only a nil error, so a rule that takes the side where `p` is not nil for the nil
edge says it logs `p`, and a real error returns at the first block without a log. -/
def sideWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2, cond := .nilTest 1 false },
    { phis := [], body := [], term := .ret none },
    { phis := [], body := [.log 1], term := .ret none } ]

theorem nilWorld_wf : nilWorld.wfB = true := by decide
theorem sideWorld_wf : sideWorld.wfB = true := by decide

/-- A nil error returns at the first block without a log call. -/
theorem nilWorld_unlogged : ¬ nilWorld.Logged [1, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl <;> simp at hq <;> subst hq <;> simp [nilWorld, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- A real error returns at the first block of `sideWorld` without a log call. -/
theorem sideWorld_unlogged : ¬ sideWorld.Logged [1, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl <;> simp at hq <;> subst hq <;> simp [sideWorld, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- **The nil edge counts, and only as a nil edge.** The summary says `nilWorld` logs `p`,
which a summary without the nil edge does not. `mustLogs_sound` turns that into what runs do:
every run that returns and was handed a real error logged `p`. The run on a nil error does not
log it, which is why the theorem has the hypothesis `AvoidsNil`. -/
theorem nil_edge_counts :
    nilWorld.wfB = true ∧ nilWorld.forwardB = true ∧ nilWorld.IsInput 1 ∧
    nilWorld.mustLogs 1 = true ∧ nilWorld.mustLogsNoNil 1 = false ∧
    (∀ τ r, Trail nilWorld τ → nilWorld.AvoidsNil 1 τ → τ.head? = some r →
      (∃ blk x, nilWorld.block? r = some blk ∧ blk.term = .ret x) → nilWorld.Logged τ 1) ∧
    Trail nilWorld [1, 0] ∧ ¬ nilWorld.AvoidsNil 1 [1, 0] ∧ ¬ nilWorld.Logged [1, 0] 1 := by
  refine ⟨nilWorld_wf, by decide, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, ?_, ?_, nilWorld_unlogged⟩
  · intro τ r hτ hn hr hret
    exact mustLogs_sound (wfB_sound nilWorld_wf) (Prog.forwardB_sound (by decide))
      ⟨_, rfl, by decide⟩ (by decide) hτ hn hr hret
  · exact Trail.step Trail.entry (by decide)
  · simp [Prog.AvoidsNil, Prog.nilEdge, nilWorld, Prog.block?]

/-- **Taking the wrong side for the nil edge is wrong.** In `sideWorld` the nil side is the
block that logs. A rule that takes the other side says `p` is logged, and the run that was
handed a real error returns at the first block without a log call. The summary says no. -/
theorem nil_side_unsound :
    sideWorld.wfB = true ∧ sideWorld.IsInput 1 ∧ sideWorld.mustLogsNonNil 1 = true ∧
    sideWorld.mustLogs 1 = false ∧
    Trail sideWorld [1, 0] ∧ sideWorld.AvoidsNil 1 [1, 0] ∧ ¬ sideWorld.Logged [1, 0] 1 := by
  refine ⟨sideWorld_wf, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, ?_, sideWorld_unlogged⟩
  · exact Trail.step Trail.entry (by decide)
  · simp [Prog.AvoidsNil, Prog.nilEdge, sideWorld, Prog.block?]

/-! ## A call of the function itself

A recursive helper that logs on its base case and calls itself on the other path logs on
every run that returns, whatever the depth of its calls. The analyzer says it does not
(`recursive_miss`): a recursive call reads the summary that is still being built, which says
nothing yet, so it counts for nothing, and the report that the summary would have given is
lost. That leans toward silence, as the rest of the analysis does.

What the helper does is a claim about calls inside a run, so it has a depth: a run at depth
`d` has calls of the function nesting at most `d` deep, and a call that logs is one that, on
every run of lower depth that was handed a real error, logged. A rule that assumes the summary
it is building (`mustLogsOpt`) is sound at every depth. -/

/-- A run that returned: it ends in a block that returns. -/
def Prog.Returned (P : Prog) (τ : List BlockId) : Prop :=
  ∃ r blk x, τ.head? = some r ∧ P.block? r = some blk ∧ blk.term = .ret x

/-- A run that completed at depth `d`: a trail that returned, and, at depth 0, enters no block
that calls the function. -/
def Prog.Done (P : Prog) (d : Nat) (τ : List BlockId) : Prop :=
  Trail P τ ∧ P.Returned τ ∧
    (d = 0 → ∀ q blk a, q ∈ τ → P.block? q = some blk → Instr.callSelf a ∉ blk.body)

/-- The run `τ` logged `p`, or, at depth `d + 1`, handed it to a call of the function that
logs its own input on every run of depth `d` that was handed a real error. -/
def Prog.LogsDeep (P : Prog) (p : ValId) : Nat → List BlockId → Prop
  | 0, τ => P.Logged τ p
  | d + 1, τ => P.Logged τ p ∨
      (P.CallSelfPass τ p ∧ ∀ σ, P.Done d σ → P.AvoidsNil p σ → P.LogsDeep p d σ)

/-- **A rule that assumes the summary it builds is sound.** When it says the helper logs `p`,
every run that completed, at any depth, and was handed a real error, logged `p` or handed it
to a call that does so on every run of lower depth. -/
theorem mustLogsOpt_sound (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p)
    (h : P.mustLogsOpt p = true) :
    ∀ (d : Nat) (τ : List BlockId), P.Done d τ → P.AvoidsNil p τ → P.LogsDeep p d τ := by
  intro d
  induction d with
  | zero =>
    rintro τ ⟨hτ, ⟨r, blk, x, hr, hb, ht⟩, hcalls⟩ hnil
    rcases logsBy_paths hwf hfw hp h hτ hnil hr ⟨blk, x, hb, ht⟩ with hl | ⟨-, ρ, q, blk', a, hs, hq, hb', hi, -⟩
    · exact hl
    · exfalso
      obtain ⟨A, rfl⟩ := hs
      exact hcalls rfl q blk' a (List.mem_append_right _ (List.mem_of_mem_head? hq)) hb' hi
  | succ d ih =>
    rintro τ ⟨hτ, ⟨r, blk, x, hr, hb, ht⟩, -⟩ hnil
    rcases logsBy_paths hwf hfw hp h hτ hnil hr ⟨blk, x, hb, ht⟩ with hl | ⟨-, hpass⟩
    · exact Or.inl hl
    · exact Or.inr ⟨hpass, fun σ hσ hn => ih σ hσ hn⟩

/-- The recursive helper of the former `must_log` spec:

    func h(p error) {
        if base() { log(p); return }
        h(p)
    } -/
def selfWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [.log 1], term := .ret none },
    { phis := [], body := [.callSelf 1], term := .ret none } ]

theorem selfWorld_wf : selfWorld.wfB = true := by decide

/-- The run that goes through the recursive call logs nothing itself. -/
theorem selfWorld_unlogged : ¬ selfWorld.Logged [2, 0] 1 := by
  rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, -⟩
  simp only [List.suffix_cons_iff, List.suffix_nil] at hs
  rcases hs with rfl | rfl | rfl <;> simp at hq <;> subst hq <;> simp [selfWorld, Prog.block?] at hb <;>
    subst hb <;> simp at hl

/-- **A recursive helper is a miss.** The helper logs `p` on every run that returns, at any
depth (`mustLogsOpt_sound`), and the run that takes the recursive path logs it only through
the call. The summary says the helper does not log, so a caller that returns the error it
handed over is not reported: `MissedWhenRecursive` of the former spec. -/
theorem recursive_miss :
    selfWorld.wfB = true ∧ selfWorld.forwardB = true ∧ selfWorld.IsInput 1 ∧
    selfWorld.mustLogs 1 = false ∧ selfWorld.mustLogsOpt 1 = true ∧
    (∀ d τ, selfWorld.Done d τ → selfWorld.AvoidsNil 1 τ → selfWorld.LogsDeep 1 d τ) ∧
    (selfWorld.Done 1 [2, 0] ∧ ¬ selfWorld.Logged [2, 0] 1 ∧ selfWorld.CallSelfPass [2, 0] 1) := by
  refine ⟨selfWorld_wf, by decide, ⟨_, rfl, by decide⟩, by decide, by decide, ?_,
    ⟨⟨Trail.step Trail.entry (by decide), ⟨2, _, _, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩,
      selfWorld_unlogged, [2, 0], 2, _, 1, List.suffix_refl _, rfl, rfl, by decide, by decide⟩⟩
  intro d τ hd hn
  exact mustLogsOpt_sound (wfB_sound selfWorld_wf) (Prog.forwardB_sound (by decide))
    ⟨_, rfl, by decide⟩ (by decide) d τ hd hn


end ErrLogReturn
