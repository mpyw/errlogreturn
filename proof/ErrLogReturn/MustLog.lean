import ErrLogReturn.Sound

/-!
# What a helper logs

`summaryLogs` (`internal/summary.go`) says that input `p` of a function is logged when
every path that returns logs it. It is a forward must-analysis over the blocks: the set a
block starts with is the intersection over its predecessors, and a log call adds the inputs
that its argument carries on every edge of a merge (`walkerMustInputs`). A caller that
passes an error to such a helper and returns it is reported, so the report is only right if
the helper logged that error on every run (`mustLogs_sound`).

An input of the model is a call in the entry block: the error the caller handed in. What
stays outside the model, and with it outside the proofs here:

* the nil edge of `summaryNilEdge` (`IfNonNil` of the spec): a branch is opaque here;
* a recursive call (`Recursive`): a call to another function is a step 5 matter.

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

/-- Block `b` has a log call whose argument `carries` the input. -/
def Prog.genBy (P : Prog) (carries : ValId → Bool) (b : BlockId) : Bool :=
  match P.block? b with
  | none => false
  | some blk =>
    blk.body.any fun i =>
      match i with
      | .log a => carries a
      | .call _ => false

/-- `gen` holds in a block on every path to `b`: the blocks before it all have it, or
`b` itself does. The entry has nothing before it (`summaryLogs`, the loop over
`fn.Blocks`). -/
def Prog.allPaths (P : Prog) (gen : BlockId → Bool) : Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (!(P.preds b).isEmpty && (P.preds b).all fun q => P.allPaths gen f q)

/-- `gen` holds in a block on some path to `b`: the rejected may rule. -/
def Prog.somePath (P : Prog) (gen : BlockId → Bool) : Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (P.preds b).any fun q => P.somePath gen f q

def Prog.returnBlocks (P : Prog) : List BlockId :=
  (List.range P.n).filter fun b =>
    match P.block? b with
    | some { term := .ret _, .. } => true
    | _ => false

/-- The summary's `logs` for input `p`: every block that returns has logged it on every
path to it. A function with no return logs nothing. -/
def Prog.mustLogs (P : Prog) (p : ValId) : Bool :=
  !P.returnBlocks.isEmpty &&
    P.returnBlocks.all fun r => P.allPaths (P.genBy (P.carries p (P.n + 1))) P.n r

/-- The rejected may rule: a helper logs `p` when some path logs it. -/
def Prog.mayLogs (P : Prog) (p : ValId) : Bool :=
  P.returnBlocks.any fun r => P.somePath (P.genBy (P.carries p (P.n + 1))) P.n r

/-- The rejected rule for a merge (the `Merged` shape of the former `must_log` spec): a merge counts as
`p` when any edge is. -/
def Prog.mayMergeLogs (P : Prog) (p : ValId) : Bool :=
  !P.returnBlocks.isEmpty &&
    P.returnBlocks.all fun r => P.allPaths (P.genBy (P.mayCarries p (P.n + 1))) P.n r

/-! ## What a run logged -/

/-- The input `p`: a call of the entry block. -/
def Prog.IsInput (P : Prog) (p : ValId) : Prop :=
  ∃ blk, P.block? 0 = some blk ∧ p ∈ blk.callDsts

/-- The run `τ` logged `p`: at some block that it entered, a log call read the error
that `p` is. `ρ` is the run at the moment it entered that block. -/
def Prog.Logged (P : Prog) (τ : List BlockId) (p : ValId) : Prop :=
  ∃ ρ q blk a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧
    Instr.log a ∈ blk.body ∧ P.val ρ a = some (p, 0)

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
did. -/
theorem allPaths_logged (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) :
    ∀ (f : Nat) (b : BlockId) (τ : List BlockId), Trail P (b :: τ) → (b :: τ).length ≤ f →
      P.allPaths (P.genBy (P.carries p (P.n + 1))) f b = true → P.Logged (b :: τ) p := by
  intro f
  induction f with
  | zero => intro b τ _ hl; simp at hl
  | succ f ih =>
    intro b τ hτ hl h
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
        | log a =>
          have hv : P.val (b :: τ) a ≠ none := hwf.val_log hτ rfl hb hi
          exact ⟨b :: τ, b, blk, a, List.suffix_refl _, rfl, hb, hi,
            carries_val hwf hfw hp _ a hgi _ hτ hv⟩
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
        obtain ⟨ρ, q', blk, a, hs, hh, hb, hi, hv⟩ :=
          ih q τ' hτ.tail hlq (hall q hqb)
        exact ⟨ρ, q', blk, a, hs.trans (List.suffix_cons _ _), hh, hb, hi, hv⟩

/-- **The summary is sound.** When `summaryLogs` says that a helper logs input `p`, every
run that reaches a return has logged `p` (the former `must_log` spec's `ReportMeansLogged`, for
the shapes of the model: a log in every path, a log of a merge of the input). -/
theorem mustLogs_sound (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) (h : P.mustLogs p = true)
    {τ : List BlockId} {r : BlockId} (hτ : Trail P τ) (hr : τ.head? = some r)
    (hret : ∃ blk x, P.block? r = some blk ∧ blk.term = .ret x) : P.Logged τ p := by
  obtain ⟨τ', rfl⟩ := head_cons hr
  obtain ⟨blk, x, hb, ht⟩ := hret
  have hrn := Trail.lt_n hwf.nonempty hfw hτ
  have hmem : r ∈ P.returnBlocks := by
    simp only [Prog.returnBlocks, List.mem_filter, List.mem_range, hrn, true_and, hb]
    rcases blk with ⟨ph, bd, tm, cd, cs⟩
    simp only at ht
    subst ht
    rfl
  simp only [Prog.mustLogs, Bool.and_eq_true, List.all_eq_true] at h
  refine allPaths_logged hwf hfw hp P.n r τ' hτ ?_ (h.2 r hmem)
  have h1 := Trail.length_le (fun p t hs => (hfw p t hs).1) hτ
  have h2 : @LT.lt Nat _ r P.n := hrn
  exact Nat.le_trans h1 (Nat.succ_le_of_lt h2)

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
    Trail someWorld [3, 2, 0] ∧ ¬ someWorld.Logged [3, 2, 0] 1 := by
  refine ⟨someWorld_wf, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, someWorld_unlogged⟩
  exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)

/-- **The `Merged` shape: counting a merge by one edge is wrong.** The log call reads
`m`, which is `p` on one edge and `q` on the other. The summary counts it as no log of `p`;
a rule that counts one edge says `p` is logged, and the run along the other edge logs
`q`. -/
theorem merge_any_edge_unsound :
    mergeWorld.wfB = true ∧ mergeWorld.IsInput 1 ∧ mergeWorld.mayMergeLogs 1 = true ∧
    mergeWorld.mustLogs 1 = false ∧
    Trail mergeWorld [3, 2, 0] ∧ ¬ mergeWorld.Logged [3, 2, 0] 1 := by
  refine ⟨mergeWorld_wf, ⟨_, rfl, by decide⟩, by decide, by decide, ?_, mergeWorld_unlogged⟩
  exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)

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

end ErrLogReturn
