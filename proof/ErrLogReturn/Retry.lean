import ErrLogReturn.Fresh

/-!
# The retry loop

The former `loop_exit` and `loop_exit_naive` specs, on the model.

    err := call()
    for attempt := 1; attempt <= N; attempt++ {
        err = call()
        if cond() { return nil }
        if guard(attempt) { log(err) }
    }
    return err

The loop's own test ends it after the last attempt. The walk from the log call may take that
exit, and reach `return err` with the error that was just logged, but only if the loop can exit
right after a log: only when the guard lets the last attempt log. In any other case the next
attempt is the last, its error was never logged, and `return err` hands that one back. The rule
(`Prog.exits`) drops the exit when the guard fails at the last value of the counter.

`retry N op guard` has the guard `attempt op k`. What is proved:

* `retry_run`: a run that logs and returns the same error exists exactly when the guard lets the
  last attempt log. This holds for every `N`, `op` and `k`, on the runs that the counter allows
  (`Run`). It is the `SilenceLosesNothing` and `ReportedWhenLastLogs` claims of the spec.
* `retry_silent_run`: when the guard fails on the last attempt, but passes on an earlier one,
  there is a run that logs and returns, and it returns another error: the analyzer's silence
  is right where a log call exists (`SilentRetriesThenGivesUp`).
* `loop_exit`: the analyzer reports the log call exactly then too, on every bound up to 4 and
  every guard against a constant up to 5. This is a check of every program in that range, not a
  proof for every `N` and `k`: `decide` does not take a variable inside a program, and the walk
  and the dominators of a program with a variable bound are not computed here.
* `loop_exit_naive`: the rejected rule, which takes every exit, reports `retry 3 .ne 3`, the
  loop that gives up on its last attempt without logging it. No run of it returns what it logged.
* `dead_silent`: a log call under `if i >= 3` in a loop that runs while `i < 3` is not reported,
  though the rule that reads no condition reports it, and no run reaches it (#70).
* `dead_noStep_silent`: the same for a loop whose step never runs, whose test reads the number
  the counter starts from, as `checkConditions` reads it.
-/

namespace ErrLogReturn

/-- The retry loop. 0: the first `err`; 1: the head, with the counter `attempt` (2) and the
φ-node `err` (4); 2: the call and the success test; 3: the guard; 4: the log; 5: the latch;
6: `return err`; 7: `return nil`. -/
def retry (N : Int) (op : CmpOp) (k : Int) : Prog where
  blocks := [
    { phis := [], body := [.call 3], term := .jump 1 },
    { phis := [⟨4, [(0, 3), (5, 1)]⟩], body := [], term := .branch 2 6,
      cond := .cmp 2 .le N, counters := [⟨2, [(0, .const 1), (5, .add 1)]⟩] },
    { phis := [], body := [.call 1], term := .branch 7 3 },
    { phis := [], body := [], term := .branch 4 5, cond := .cmp 2 op k },
    { phis := [], body := [.log 1], term := .jump 5 },
    { phis := [], body := [], term := .jump 1 },
    { phis := [], body := [], term := .ret (some 4) },
    { phis := [], body := [], term := .ret none } ]

section
variable {N : Int} {op : CmpOp} {k : Int}

theorem lt8 (q : Nat) (h : q < 8) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega

theorem ge8 (q : Nat) (h : ¬ q < 8) : 8 ≤ q := by omega

/-- The edges of the loop. -/
theorem retry_succ {p t : BlockId} (h : t ∈ (retry N op k).succs p) :
    (p = 0 ∧ t = 1) ∨ (p = 1 ∧ (t = 2 ∨ t = 6)) ∨ (p = 2 ∧ (t = 7 ∨ t = 3)) ∨
    (p = 3 ∧ (t = 4 ∨ t = 5)) ∨ (p = 4 ∧ t = 5) ∨ (p = 5 ∧ t = 1) := by
  by_cases hp : p < 8
  · rcases lt8 p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Prog.succs, Prog.block?, retry, Term.succs]
  · have : (retry N op k).block? p = none := by
      unfold Prog.block? retry
      apply List.getElem?_eq_none
      simp only [List.length_cons, List.length_nil]
      exact ge8 p hp
    simp [Prog.succs, this] at h

/-- Only the entry block is entered from nowhere. -/
theorem retry_zero {τ : List BlockId} (h : Trail (retry N op k) (0 :: τ)) : τ = [] := by
  cases τ with
  | nil => rfl
  | cons p τ' =>
    have hs := h.succ
    rcases retry_succ hs with ⟨_, h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1⟩ |
      ⟨_, h1⟩ <;> exact absurd h1 (by decide)

/-- Where a run that is in each block came from. -/
theorem retry_pred {t : BlockId} {τ : List BlockId} (h : Trail (retry N op k) (t :: τ)) :
    (t = 0 ∧ τ = []) ∨ (t = 1 ∧ (τ = [0] ∨ ∃ τ', τ = 5 :: τ')) ∨
    (t = 2 ∧ ∃ τ', τ = 1 :: τ') ∨ (t = 3 ∧ ∃ τ', τ = 2 :: τ') ∨
    (t = 4 ∧ ∃ τ', τ = 3 :: τ') ∨ (t = 5 ∧ ((∃ τ', τ = 3 :: τ') ∨ ∃ τ', τ = 4 :: τ')) ∨
    (t = 6 ∧ ∃ τ', τ = 1 :: τ') ∨ (t = 7 ∧ ∃ τ', τ = 2 :: τ') := by
  cases τ with
  | nil =>
    cases h with
    | entry => exact Or.inl ⟨rfl, rfl⟩
  | cons p τ' =>
    have hs := h.succ
    have hp : Trail (retry N op k) (p :: τ') := by cases h with | step h' _ => exact h'
    rcases retry_succ hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [retry_zero hp]; exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, τ', rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, τ', rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, τ', rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, τ', rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, τ', rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨τ', rfl⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨τ', rfl⟩⟩)))))
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨τ', rfl⟩⟩)

/-! ## The counter along a run -/

theorem cval_other {t : BlockId} (ht : t ≠ 1) (ht8 : t < 8) (rest : List BlockId) :
    (retry N op k).cval 2 (t :: rest) = (retry N op k).cval 2 rest := by
  rcases lt8 t ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl ht | simp [Prog.cval, Prog.block?, retry]

theorem cval_head0 (rest : List BlockId) : (retry N op k).cval 2 (1 :: 0 :: rest) = some 1 := by
  simp [Prog.cval, Prog.block?, retry]

theorem cval_head5 (rest : List BlockId) :
    (retry N op k).cval 2 (1 :: 5 :: rest) = ((retry N op k).cval 2 rest).map (· + 1) := by
  simp [Prog.cval, Prog.block?, retry]

theorem canTake_head2 (τ : List BlockId) {v : Int} (hv : (retry N op k).cval 2 (1 :: τ) = some v) :
    (retry N op k).canTake 1 τ 2 = decide (v ≤ N) := by
  simp [Prog.canTake, Prog.block?, retry, hv, CmpOp.holds] at *

theorem canTake_head6 (τ : List BlockId) {v : Int} (hv : (retry N op k).cval 2 (1 :: τ) = some v) :
    (retry N op k).canTake 1 τ 6 = !decide (v ≤ N) := by
  simp [Prog.canTake, Prog.block?, retry, hv, CmpOp.holds] at *

theorem canTake_guard4 (τ : List BlockId) {v : Int} (hv : (retry N op k).cval 2 (3 :: τ) = some v) :
    (retry N op k).canTake 3 τ 4 = op.holds v k := by
  simp [Prog.canTake, Prog.block?, retry, hv] at *

theorem canTake_guard5 (τ : List BlockId) {v : Int} (hv : (retry N op k).cval 2 (3 :: τ) = some v) :
    (retry N op k).canTake 3 τ 5 = !op.holds v k := by
  simp [Prog.canTake, Prog.block?, retry, hv] at *

theorem canTake_other {p : BlockId} (hp1 : p ≠ 1) (hp3 : p ≠ 3) (hp8 : p < 8) (τ : List BlockId)
    (t : BlockId) : (retry N op k).canTake p τ t = true := by
  rcases lt8 p hp8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hp1 | exact absurd rfl hp3 | simp [Prog.canTake, Prog.block?, retry]

/-- Once a run has entered the head, the counter has a value. -/
theorem retry_cval {τ : List BlockId} (h : Run (retry N op k) τ) (hne : τ ≠ [0]) :
    ∃ v, (retry N op k).cval 2 τ = some v := by
  induction h with
  | entry => exact absurd rfl hne
  | @step p t τ h hs hc ih =>
    have hlt : t < 8 := by
      rcases retry_succ hs with ⟨_, h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, h1⟩ |
        ⟨_, h1⟩ <;> subst h1 <;> decide
    by_cases ht1 : t = 1
    · subst ht1
      rcases retry_succ hs with ⟨rfl, -⟩ | ⟨rfl, h1 | h1⟩ | ⟨rfl, h1 | h1⟩ | ⟨rfl, h1 | h1⟩ |
        ⟨rfl, h1⟩ | ⟨rfl, -⟩
      · rw [retry_zero h.trail]
        exact ⟨1, cval_head0 _⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · obtain ⟨v, hv⟩ := ih (by simp)
        rw [cval_other (by decide) (by decide)] at hv
        exact ⟨v + 1, by rw [cval_head5, hv]; rfl⟩
    · rw [cval_other ht1 hlt]
      apply ih
      intro hp
      obtain ⟨rfl, -⟩ := List.cons.inj hp
      rcases retry_succ hs with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        first | exact ht1 h1 | exact absurd h0 (by decide)

/-! ## A run that logs and returns what it logged -/

/-- Each block, and the block it is entered from. -/
theorem pred1 {τ : List BlockId} (h : Trail (retry N op k) (1 :: τ)) :
    τ = [0] ∨ ∃ τ', τ = 5 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

theorem pred2 {τ : List BlockId} (h : Trail (retry N op k) (2 :: τ)) : ∃ τ', τ = 1 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

theorem pred3 {τ : List BlockId} (h : Trail (retry N op k) (3 :: τ)) : ∃ τ', τ = 2 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

theorem pred4 {τ : List BlockId} (h : Trail (retry N op k) (4 :: τ)) : ∃ τ', τ = 3 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

theorem pred5 {τ : List BlockId} (h : Trail (retry N op k) (5 :: τ)) :
    (∃ τ', τ = 3 :: τ') ∨ ∃ τ', τ = 4 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

theorem pred6 {τ : List BlockId} (h : Trail (retry N op k) (6 :: τ)) : ∃ τ', τ = 1 :: τ' := by
  rcases retry_pred h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ |
    ⟨h0, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact h1
  all_goals exact absurd h0 (by decide)

/-- Only block 6 returns an error, and it returns the φ-node `4`. -/
theorem retry_ret {a : BlockId} {blk : Block} {w : ValId}
    (hb : (retry N op k).block? a = some blk) (ht : blk.term = .ret (some w)) : a = 6 ∧ w = 4 := by
  by_cases ha : a < 8
  · rcases lt8 a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Prog.block?, retry] at hb <;> subst hb <;> simp_all
  · have : (retry N op k).block? a = none := by
      unfold Prog.block? retry
      apply List.getElem?_eq_none
      simp only [List.length_cons, List.length_nil]
      exact ge8 a ha
    rw [this] at hb
    cases hb

theorem retry_val_exit (X : List BlockId) :
    (retry N op k).val (6 :: 1 :: 5 :: X) 4 = (retry N op k).val X 1 := by
  simp [Prog.val, Prog.block?, retry, Phi.edge, Block.callDsts]

theorem retry_val_skip {t : BlockId} (ht : t ≠ 2) (ht8 : t < 8) (X : List BlockId) :
    (retry N op k).val (t :: X) 1 = (retry N op k).val X 1 := by
  rcases lt8 t ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl ht | simp [Prog.val, Prog.block?, retry, Block.callDsts, Instr.callDst]

theorem retry_val_call (X : List BlockId) :
    (retry N op k).val (2 :: X) 1 = some (1, X.length) := by
  simp [Prog.val, Prog.block?, retry, Block.callDsts, Instr.callDst]

/-- The head of a suffix is in the run. -/
theorem suffix_head {σ τ : List BlockId} {b : BlockId} (h : σ <:+ τ) (hσ : σ.head? = some b) :
    b ∈ τ := by
  obtain ⟨σ', rfl⟩ := head_cons hσ
  exact h.subset (by simp)

/-- A suffix that starts with `b` is not the whole of a run that starts with `a`. -/
theorem suffix_tail {σ l : List BlockId} {a b : BlockId} (h : σ <:+ a :: l)
    (hσ : σ.head? = some b) (hab : a ≠ b) : σ <:+ l := by
  rcases List.suffix_cons_iff.mp h with rfl | h
  · simp at hσ; exact absurd hσ hab
  · exact h

/-- The return of the exit hands back the error of the latest call. When that call is before
the log's own iteration, the log did not log it. -/
theorem retry_exit_far {X ρ σ : List BlockId} {id : Ident}
    (hX : (retry N op k).val X 1 = some (1, (1 :: ρ).length))
    (hvσ : (retry N op k).val σ 1 = some id) (hsuf : σ <:+ ρ)
    (hvτ : (retry N op k).val (6 :: 1 :: 5 :: X) 4 = some id) : False := by
  rw [retry_val_exit, hX] at hvτ
  have h1 := val_lt σ 1 id hvσ
  have h2 := hsuf.length_le
  have : id = (1, (1 :: ρ).length) := (Option.some.inj hvτ).symm
  subst this
  simp only [List.length_cons] at h1 h2
  omega

/-- A run that logs at attempt `a` and returns the error of `a` has `a` at the last value. -/
theorem retry_run_holds {σ τ : List BlockId} (hrun : Run (retry N op k) τ)
    (hσ : σ.head? = some 4) (hs : (retry N op k).Same σ τ 1) : op.holds N k = true := by
  obtain ⟨hsuf, w, id, hret, hvσ, hvτ⟩ := hs
  obtain ⟨a, ρ, blk, rfl, hba, hterm⟩ := returns_spec hret
  obtain ⟨rfl, rfl⟩ := retry_ret hba hterm
  have h4 := suffix_head hsuf hσ
  -- the exit follows the head
  obtain ⟨ρ, rfl⟩ := pred6 hrun.trail
  obtain ⟨hr1, -, hc6⟩ := hrun.inv
  rcases pred1 hr1.trail with rfl | ⟨ρ3, rfl⟩
  · simp at h4
  obtain ⟨hr2, -, -⟩ := hr1.inv
  rcases pred5 hr2.trail with ⟨ρ4, rfl⟩ | ⟨ρ4, rfl⟩
  · -- the call of block 2 is between the log and the return
    obtain ⟨hr3, -, -⟩ := hr2.inv
    obtain ⟨ρ5, rfl⟩ := pred3 hr3.trail
    obtain ⟨hr4, -, -⟩ := hr3.inv
    obtain ⟨ρ6, rfl⟩ := pred2 hr4.trail
    have h := suffix_tail hsuf hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    refine (retry_exit_far (X := 3 :: 2 :: 1 :: ρ6) ?_ hvσ h hvτ).elim
    rw [retry_val_skip (by decide) (by decide)]
    exact retry_val_call _
  · -- the log block 4 is entered from the guard, in some iteration
    obtain ⟨hr3, -, -⟩ := hr2.inv
    obtain ⟨ρ5, rfl⟩ := pred4 hr3.trail
    obtain ⟨hr4, -, hc4⟩ := hr3.inv
    obtain ⟨ρ6, rfl⟩ := pred3 hr4.trail
    obtain ⟨hr5, -, -⟩ := hr4.inv
    obtain ⟨ρ7, rfl⟩ := pred2 hr5.trail
    obtain ⟨hr6, -, hc2⟩ := hr5.inv
    have h := suffix_tail hsuf hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    have h := suffix_tail h hσ (by decide)
    rcases List.suffix_cons_iff.mp h with rfl | h
    · -- the log of the same iteration: the counter is at its last value
      obtain ⟨v, hv⟩ := retry_cval hr6 (by simp)
      have e2 := canTake_head2 ρ7 hv
      rw [hc2] at e2
      have hv3 : (retry N op k).cval 2 (3 :: 2 :: 1 :: ρ7) = some v := by
        rw [cval_other (by decide) (by decide), cval_other (by decide) (by decide)]
        exact hv
      have e4 := canTake_guard4 (2 :: 1 :: ρ7) hv3
      rw [hc4] at e4
      have hv6 : (retry N op k).cval 2 (1 :: 5 :: 4 :: 3 :: 2 :: 1 :: ρ7) = some (v + 1) := by
        rw [cval_head5, cval_other (by decide) (by decide), cval_other (by decide) (by decide),
          cval_other (by decide) (by decide), hv]
        rfl
      have e6 := canTake_head6 (5 :: 4 :: 3 :: 2 :: 1 :: ρ7) hv6
      rw [hc6] at e6
      have e2' : v ≤ N := by simpa using e2.symm
      have e6' : ¬ (v + 1 ≤ N) := by simpa using e6.symm
      have : v = N := by omega
      subst this
      exact e4.symm
    · -- an earlier iteration: the next call is between
      have h := suffix_tail h hσ (by decide)
      have h := suffix_tail h hσ (by decide)
      have h := suffix_tail h hσ (by decide)
      refine (retry_exit_far (X := 4 :: 3 :: 2 :: 1 :: ρ7) ?_ hvσ h hvτ).elim
      rw [retry_val_skip (by decide) (by decide), retry_val_skip (by decide) (by decide)]
      exact retry_val_call _

/-! ## The runs that exist -/

theorem succ12 : 2 ∈ (retry N op k).succs 1 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ16 : 6 ∈ (retry N op k).succs 1 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ23 : 3 ∈ (retry N op k).succs 2 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ34 : 4 ∈ (retry N op k).succs 3 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ35 : 5 ∈ (retry N op k).succs 3 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ45 : 5 ∈ (retry N op k).succs 4 := by simp [Prog.succs, Prog.block?, retry, Term.succs]
theorem succ51 : 1 ∈ (retry N op k).succs 5 := by simp [Prog.succs, Prog.block?, retry, Term.succs]

/-- From the head at counter `j ≤ N`, an attempt that logs, and the head again at `j + 1`. -/
theorem retry_iter_log {H0 : List BlockId} {j : Int} (hr : Run (retry N op k) (1 :: H0))
    (hv : (retry N op k).cval 2 (1 :: H0) = some j) (hj : j ≤ N) (hg : op.holds j k = true) :
    Run (retry N op k) (1 :: 5 :: 4 :: 3 :: 2 :: 1 :: H0) ∧
      (retry N op k).cval 2 (1 :: 5 :: 4 :: 3 :: 2 :: 1 :: H0) = some (j + 1) := by
  have hv3 : (retry N op k).cval 2 (3 :: 2 :: 1 :: H0) = some j := by
    rw [cval_other (by decide) (by decide), cval_other (by decide) (by decide)]; exact hv
  have r2 := Run.step hr succ12 (by rw [canTake_head2 _ hv]; simpa using hj)
  have r3 := Run.step r2 succ23 (canTake_other (by decide) (by decide) (by decide) _ _)
  have r4 := Run.step r3 succ34 (by rw [canTake_guard4 _ hv3]; exact hg)
  have r5 := Run.step r4 succ45 (canTake_other (by decide) (by decide) (by decide) _ _)
  refine ⟨Run.step r5 succ51 (canTake_other (by decide) (by decide) (by decide) _ _), ?_⟩
  rw [cval_head5, cval_other (by decide) (by decide), cval_other (by decide) (by decide),
    cval_other (by decide) (by decide), hv]
  rfl

/-- From the head at counter `j ≤ N`, an attempt whose guard fails, and the head again. -/
theorem retry_iter_skip {H0 : List BlockId} {j : Int} (hr : Run (retry N op k) (1 :: H0))
    (hv : (retry N op k).cval 2 (1 :: H0) = some j) (hj : j ≤ N) (hg : op.holds j k = false) :
    Run (retry N op k) (1 :: 5 :: 3 :: 2 :: 1 :: H0) ∧
      (retry N op k).cval 2 (1 :: 5 :: 3 :: 2 :: 1 :: H0) = some (j + 1) := by
  have hv3 : (retry N op k).cval 2 (3 :: 2 :: 1 :: H0) = some j := by
    rw [cval_other (by decide) (by decide), cval_other (by decide) (by decide)]; exact hv
  have r2 := Run.step hr succ12 (by rw [canTake_head2 _ hv]; simpa using hj)
  have r3 := Run.step r2 succ23 (canTake_other (by decide) (by decide) (by decide) _ _)
  have r5 := Run.step r3 succ35 (by rw [canTake_guard5 _ hv3, hg]; rfl)
  refine ⟨Run.step r5 succ51 (canTake_other (by decide) (by decide) (by decide) _ _), ?_⟩
  rw [cval_head5, cval_other (by decide) (by decide), cval_other (by decide) (by decide),
    hv]
  rfl

/-- The runs to the head at attempt `m + 1`, which log on every attempt whose guard passes. -/
theorem retry_attempts : ∀ m : Nat, (m : Int) + 1 ≤ N →
    ∃ H, Run (retry N op k) H ∧ H.head? = some 1 ∧
      (retry N op k).cval 2 H = some ((m : Int) + 1) ∧
      ((∃ j : Int, 1 ≤ j ∧ j ≤ m ∧ op.holds j k = true) → 4 ∈ H) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨[1, 0], Run.step Run.entry (by simp [Prog.succs, Prog.block?, retry, Term.succs])
      (canTake_other (by decide) (by decide) (by decide) _ _), rfl, ?_, ?_⟩
    · simpa using cval_head0 (N := N) (op := op) (k := k) []
    · rintro ⟨j, h1, h2, -⟩
      simp at h2
      omega
  | succ m ih =>
    intro hm
    obtain ⟨H, hr, hh, hv, hlog⟩ := ih (by omega)
    obtain ⟨H0, rfl⟩ := head_cons hh
    have hj : ((m : Int) + 1) ≤ N := by omega
    cases hg : op.holds ((m : Int) + 1) k
    · obtain ⟨hr', hv'⟩ := retry_iter_skip hr hv hj hg
      refine ⟨_, hr', rfl, ?_, ?_⟩
      · rw [hv']; push_cast; rfl
      · rintro ⟨j, h1, h2, h3⟩
        have : j ≤ m := by
          by_cases hjm : j = (m : Int) + 1
          · subst hjm; rw [hg] at h3; cases h3
          · push_cast at h2; omega
        have := hlog ⟨j, h1, this, h3⟩
        simp [this]
    · obtain ⟨hr', hv'⟩ := retry_iter_log hr hv hj hg
      refine ⟨_, hr', rfl, ?_, ?_⟩
      · rw [hv']; push_cast; rfl
      · intro _; simp

/-- The attempts, then the one that ends the loop: `m + 1 = N`. -/
theorem retry_last {N : Int} (hN : 1 ≤ N) : ∃ m : Nat, (m : Int) + 1 = N :=
  ⟨(N - 1).toNat, by omega⟩

/-- **`ReportedWhenLastLogs`, and `SilenceLosesNothing`.** A run that logs an error and
returns that same error exists exactly when the guard lets the last attempt log. It holds
for every bound `N ≥ 1` and every guard `attempt op k`, on the runs that the counter allows. -/
theorem retry_run (hN : 1 ≤ N) :
    (∃ σ τ, Run (retry N op k) τ ∧ σ.head? = some 4 ∧ (retry N op k).Same σ τ 1) ↔
      op.holds N k = true := by
  constructor
  · rintro ⟨σ, τ, hrun, hσ, hs⟩
    exact retry_run_holds hrun hσ hs
  · intro hg
    obtain ⟨m, hm⟩ := retry_last hN
    obtain ⟨H, hr, hh, hv, -⟩ := retry_attempts (N := N) (op := op) (k := k) m (by omega)
    obtain ⟨H0, rfl⟩ := head_cons hh
    rw [hm] at hv
    obtain ⟨hr1, hv1⟩ := retry_iter_log hr hv (Int.le_refl N) hg
    have hr6 := Run.step hr1 succ16
      (by rw [canTake_head6 _ hv1]; have : ¬ (N + 1 ≤ N) := by omega
          simp [this])
    refine ⟨4 :: 3 :: 2 :: 1 :: H0, 6 :: 1 :: 5 :: 4 :: 3 :: 2 :: 1 :: H0, hr6, rfl,
      ⟨[6, 1, 5], rfl⟩, 4, (1, (1 :: H0).length), ?_, ?_, ?_⟩
    · simp [Prog.returns, Prog.block?, retry]
    · rw [retry_val_skip (by decide) (by decide), retry_val_skip (by decide) (by decide)]
      exact retry_val_call _
    · rw [retry_val_exit, retry_val_skip (by decide) (by decide),
        retry_val_skip (by decide) (by decide)]
      exact retry_val_call _

/-- **`SilentRetriesThenGivesUp`.** When the guard fails on the last attempt but lets an earlier
one log, a run logs, and goes on to return: not the error it logged, as `retry_run` shows. -/
theorem retry_silent_run (hN : 1 ≤ N) (hg : op.holds N k = false)
    (hj : ∃ j : Int, 1 ≤ j ∧ j < N ∧ op.holds j k = true) :
    ∃ τ, Run (retry N op k) τ ∧ 4 ∈ τ ∧ (retry N op k).returns τ = some 4 := by
  obtain ⟨m, hm⟩ := retry_last hN
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  obtain ⟨H, hr, hh, hv, hlog⟩ := retry_attempts (N := N) (op := op) (k := k) m (by omega)
  have h4 := hlog ⟨j, hj1, by omega, hj3⟩
  obtain ⟨H0, rfl⟩ := head_cons hh
  rw [hm] at hv
  obtain ⟨hr1, hv1⟩ := retry_iter_skip hr hv (Int.le_refl N) hg
  have hr6 := Run.step hr1 succ16
      (by rw [canTake_head6 _ hv1]; have : ¬ (N + 1 ≤ N) := by omega
          simp [this])
  refine ⟨_, hr6, ?_, by simp [Prog.returns, Prog.block?, retry]⟩
  simp at h4
  simp [h4]

end

/-! ## The analyzer on the loop -/

def ops : List CmpOp := [.eq, .ne, .lt, .le, .gt, .ge]

/-- The analyzer's answer on every retry loop of up to four attempts, whose guard compares
the attempt with a constant from 0 to 5: the program is well formed, and the analyzer reports
the log call exactly when the guard lets the last attempt log. -/
theorem retry_reports : ∀ N ∈ [1, 2, 3, 4], ∀ op ∈ ops, ∀ k ∈ [0, 1, 2, 3, 4, 5],
    (retry N op k).wfB = true ∧
    (retry N op k).reports.map (·.site) = if op.holds N k = true then [(4, 0)] else [] := by
  decide +kernel

/-- **`loop_exit`.** On every retry loop of that range, the analyzer reports the log call
exactly when a run logs an error and returns the same one: exactly when the guard lets the last
attempt log. -/
theorem loop_exit {N : Int} {op : CmpOp} {k : Int} (hN : N ∈ [1, 2, 3, 4]) (hop : op ∈ ops)
    (hk : k ∈ [0, 1, 2, 3, 4, 5]) :
    (retry N op k).wfB = true ∧
    ((retry N op k).reports ≠ [] ↔
      ∃ σ τ, Run (retry N op k) τ ∧ σ.head? = some 4 ∧ (retry N op k).Same σ τ 1) := by
  obtain ⟨hw, hrep⟩ := retry_reports N hN op hop k hk
  have hN1 : 1 ≤ N := by simp at hN; omega
  refine ⟨hw, ?_⟩
  rw [retry_run hN1]
  cases hg : op.holds N k
  · rw [hg] at hrep
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hrep
    simp [hrep]
  · rw [hg] at hrep
    simp only [↓reduceIte] at hrep
    constructor
    · intro; rfl
    · intro
      intro h
      rw [h] at hrep
      simp at hrep

/-- **`loop_exit_naive`.** The rejected rule takes every exit, and reports `retry 3 .ne 3`,
the loop that gives up on its last attempt without logging it:

    for attempt := 1; attempt <= 3; attempt++ {
        err = call()
        if cond() { return nil }
        if attempt != 3 { log(err) }
    }
    return err

The walk from the log of attempt 1 or 2 takes the head's exit, and `return err` hands back the
error of attempt 3, which was never logged. No run logs an error and returns that same one.
The analyzer is silent on it, and a run that logs and returns exists, so the silence is not
for want of logs. -/
theorem loop_exit_naive :
    (retry 3 .ne 3).wfB = true ∧ (retry 3 .ne 3).reportsWith true false ≠ [] ∧
    (retry 3 .ne 3).reports = [] ∧
    (∀ σ τ, Run (retry 3 .ne 3) τ → σ.head? = some 4 → ¬ (retry 3 .ne 3).Same σ τ 1) ∧
    ∃ τ, Run (retry 3 .ne 3) τ ∧ 4 ∈ τ ∧ (retry 3 .ne 3).returns τ = some 4 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro σ τ hrun hσ hs
    exact absurd (retry_run_holds hrun hσ hs) (by decide)
  · exact retry_silent_run (by decide) (by decide) ⟨1, by decide, by decide, by decide⟩

/-! ## The rule only adds silence -/

theorem walksIn_mono {P : Prog} (ex : List (BlockId × BlockId)) (b : BlockId) :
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

/-! ## A branch the loop condition rules out

    err := call()
    for i := 0; i < 3; i++ {
        if i >= 3 { log(err); break }
    }
    return err

The log call never runs: the loop runs only while `i < 3`. The walk from it reaches
`return err`, so the rule that reads no condition reports it (#70). The analyzer does not: the
comparisons that the branches the log sits under fix contradict (`Prog.dead`). -/

/-- 0: `err`; 1: the head, with the counter `i` (2); 2: the guard; 3: the log; 4: the latch;
5: `return err`. -/
def deadWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .jump 1 },
    { phis := [], body := [], term := .branch 2 5,
      cond := .cmp 2 .lt 3, counters := [⟨2, [(0, .const 0), (4, .add 1)]⟩] },
    { phis := [], body := [], term := .branch 3 4, cond := .cmp 2 .ge 3 },
    { phis := [], body := [.log 1], term := .jump 5 },
    { phis := [], body := [], term := .jump 1 },
    { phis := [], body := [], term := .ret (some 1) } ]

theorem lt6 (q : Nat) (h : q < 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega

theorem dead_succ {p t : BlockId} (h : t ∈ deadWorld.succs p) :
    (p = 0 ∧ t = 1) ∨ (p = 1 ∧ (t = 2 ∨ t = 5)) ∨ (p = 2 ∧ (t = 3 ∨ t = 4)) ∨
    (p = 3 ∧ t = 5) ∨ (p = 4 ∧ t = 1) := by
  by_cases hp : p < 6
  · rcases lt6 p hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Prog.succs, Prog.block?, deadWorld, Term.succs]
  · have : deadWorld.block? p = none := by
      unfold Prog.block? deadWorld
      apply List.getElem?_eq_none
      simp only [List.length_cons, List.length_nil]
      exact Nat.le_of_not_lt hp
    simp [Prog.succs, this] at h

theorem dead_cval_other {t : BlockId} (ht : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5)
    (rest : List BlockId) : deadWorld.cval 2 (t :: rest) = deadWorld.cval 2 rest := by
  rcases ht with rfl | rfl | rfl | rfl <;> simp [Prog.cval, Prog.block?, deadWorld]

theorem dead_some {q : BlockId} {τ : List BlockId} (hq : q ≠ 0)
    (h : q :: τ = [0] ∨ (deadWorld.cval 2 (q :: τ)).isSome) : (deadWorld.cval 2 (q :: τ)).isSome := by
  rcases h with h | h
  · simp at h; exact absurd h.1 hq
  · exact h

/-- On every run the counter has a value once the run is past the entry, and no run is in the
log's block. -/
theorem dead_inv {τ : List BlockId} (h : Run deadWorld τ) :
    (τ = [0] ∨ (deadWorld.cval 2 τ).isSome) ∧ τ.head? ≠ some 3 := by
  induction h with
  | entry => exact ⟨Or.inl rfl, by decide⟩
  | @step p t τ h1 hs hc ih =>
    rcases dead_succ hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ⟨Or.inr (by simp [Prog.cval, Prog.block?, deadWorld]), by simp⟩
    · exact ⟨Or.inr (by rw [dead_cval_other (by decide)]; exact dead_some (by decide) ih.1),
        by simp⟩
    · exact ⟨Or.inr (by rw [dead_cval_other (by decide)]; exact dead_some (by decide) ih.1),
        by simp⟩
    · -- The guard `i >= 3` holds where the head let `i < 3` in.
      exfalso
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (dead_some (by decide) ih.1)
      cases h1 with
      | step h1' hs1 hc1 =>
        rename_i q τ'
        rcases dead_succ hs1 with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          try exact absurd h (by decide)
        have hv' : deadWorld.cval 2 (1 :: τ') = some v := by
          rw [← dead_cval_other (Or.inl rfl)]; exact hv
        simp only [Prog.canTake, Prog.block?, deadWorld] at hc hc1 hv hv'
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hc hc1
        rw [hv] at hc
        rw [hv'] at hc1
        simp [CmpOp.holds] at hc hc1
        omega
    · exact ⟨Or.inr (by rw [dead_cval_other (by decide)]; exact dead_some (by decide) ih.1),
        by simp⟩
    · exact ⟨Or.inr (by rw [dead_cval_other (by decide)]; exact dead_some (by decide) ih.1),
        by simp⟩
    · refine ⟨Or.inr ?_, by simp⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (dead_some (by decide) ih.1)
      simp [Prog.cval, Prog.block?, deadWorld] at hv ⊢
      simp [hv]

/-- **A branch the loop condition rules out is not a log site** (#70). The program is well
formed, its log block is dead, and the analyzer is silent. The rule that reads no condition
reports the log call, and no run that the counter allows reaches it. -/
theorem dead_silent :
    deadWorld.wfB = true ∧ deadWorld.dead 3 = true ∧ deadWorld.reports = [] ∧
    (deadWorld.sites.filterMap fun (b, i, v) => deadWorld.reportWith true true b i v) ≠ [] ∧
    ∀ τ, Run deadWorld τ → τ.head? ≠ some 3 :=
  ⟨by decide, by decide, by decide, by decide, fun _ h => (dead_inv h).2⟩

/-! ## A loop whose step never runs

    err := call()
    for i := s; i < 4; i-- {
        if i <= 3 { return nil } else { log(err); return err }
    }
    return err

Both branches of the body return, so the step never runs and there is no counter: both tests
read `s`. The else needs `s < 4` and `s > 3`, so it never runs. -/

/-- 0: `err`, and the test `s < 4` of `s` (2); 1: the test `s <= 3`; 2: `return nil`;
3: the log and `return err`; 4: `return err`. -/
def noStepWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 4, cond := .cmp 2 .lt 4 },
    { phis := [], body := [], term := .branch 2 3, cond := .cmp 2 .le 3 },
    { phis := [], body := [], term := .ret none },
    { phis := [], body := [.log 1], term := .ret (some 1) },
    { phis := [], body := [], term := .ret (some 1) } ]

/-- **A branch on the number a counter starts from is read too**. The program is well formed,
its log block is dead, and the analyzer is silent, though the rule that reads no condition
reports the log call. -/
theorem dead_noStep_silent :
    noStepWorld.wfB = true ∧ noStepWorld.dead 3 = true ∧ noStepWorld.reports = [] ∧
    (noStepWorld.sites.filterMap fun (b, i, v) => noStepWorld.reportWith true true b i v) ≠ [] :=
  ⟨by decide, by decide, by decide, by decide⟩

end ErrLogReturn
