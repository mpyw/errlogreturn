import ErrLogReturn.Sound

/-!
# A value defined again after the log is new

The former `fresh_value` and `fresh_value_naive` specs checked one loop,

    for { err := do(); log(err); return err }

with its iterations numbered. The model has loops of any shape, and the theorems here
cover every program of it.

* `fresh_new`: a call that the walk enters again after the log makes a new error. This is
  the rule's ground truth: the walk does not match the value logged with what the next
  iteration makes of the same SSA name.
* `sound` (in `Sound.lean`) turns the rule into `NeverReportsAFreshValue`: a report holds
  on every run. Here, `reportsWithin_sound` says the same of a walk that gave up
  (`checkMaxSteps`), and `reportsWithin_eq` when it did not.

What a rule that compares SSA values alone reports, and one that reads the operand of a φ-node by
reference (#60), is counted on generated programs, whose runs disprove those reports
(`TestAnalyzerAgreesWithLean`).
-/

namespace ErrLogReturn

variable {P : Prog}

/-! ## A call that runs again is a new error -/

/-- The point of the run at which a call ran is shorter than the run. -/
private theorem val_lt : ∀ (ρ : List BlockId) (x : ValId) (id : Ident), P.val ρ x = some id →
    id.2 < ρ.length := by
  intro ρ
  induction ρ with
  | nil => intro x id h; simp [Prog.val] at h
  | cons q τ ih =>
    intro x id h
    unfold Prog.val at h
    cases hb : P.block? q with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb] at h
      by_cases hc : blk.callDsts.contains x = true
      · simp only [hc, ite_true, Option.some.injEq] at h
        subst h
        simp
      · simp only [hc, Bool.false_eq_true, ite_false] at h
        cases hf : blk.phis.find? (·.dst == x) with
        | none =>
          simp only [hf] at h
          have := ih x id h
          simp only [List.length_cons]
          omega
        | some φ =>
          simp only [hf] at h
          cases τ with
          | nil => simp at h
          | cons p τ' =>
            simp only at h
            cases he : φ.edge p with
            | none => simp [he] at h
            | some e =>
              simp only [he, Option.bind_some] at h
              have := ih e id h
              simp only [List.length_cons] at this ⊢
              omega

private theorem WF.trail_block (hwf : WF P) {a : BlockId} {ρ : List BlockId} (h : Trail P (a :: ρ)) :
    ∃ blk, P.block? a = some blk := by
  cases h with
  | entry => exact block_of_lt hwf.nonempty
  | step _ hs => exact block_of_lt (hwf.edges _ _ hs)

/-- A call of a block in the prefix `A` of a run makes its value at a point of the run no
earlier than the start of the rest `σ`. -/
private theorem val_call_prefix (hwf : WF P) {x : ValId} {q : BlockId} {blk : Block}
    (hb : P.block? q = some blk) (hc : x ∈ blk.callDsts) :
    ∀ (A σ : List BlockId), Trail P (A ++ σ) → q ∈ A →
      ∃ m, σ.length ≤ m ∧ P.val (A ++ σ) x = some (x, m) := by
  intro A
  induction A with
  | nil => intro σ _ h; simp at h
  | cons a A ih =>
    intro σ htr hq
    have htr' : Trail P (a :: (A ++ σ)) := htr
    obtain ⟨blka, hba⟩ := hwf.trail_block htr'
    by_cases hca : x ∈ blka.callDsts
    · refine ⟨(A ++ σ).length, by simp, ?_⟩
      exact val_call hba hca
    · have hqa : q ≠ a := by
        rintro rfl
        have := Option.some.inj (hb.symm.trans hba)
        subst this
        exact hca hc
      have hqA : q ∈ A := by
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h hqa
        · exact h
      have hnophi : blka.phis.find? (·.dst == x) = none := by
        cases hf : blka.phis.find? (·.dst == x) with
        | none => rfl
        | some φ =>
          exfalso
          obtain ⟨hφ, hd⟩ := find_phi_dst hf
          have := hwf.unique a q blka blk x hba hb (hd ▸ Block.mem_defs_phi hφ)
            (Block.mem_defs_call hc)
          exact hqa this.symm
      have hne : A ++ σ ≠ [] := by
        intro h
        have := (List.append_eq_nil_iff.mp h).1
        simp [this] at hqA
      have htr2 : Trail P (A ++ σ) := Trail.suffix (A := [a]) htr' hne
      obtain ⟨m, hm, hv⟩ := ih σ htr2 hqA
      refine ⟨m, hm, ?_⟩
      have : P.val (a :: (A ++ σ)) x = P.val (A ++ σ) x := val_other hba hca hnophi
      exact this.trans hv

/-- **A value defined again after the log is new.** If the walk, which follows a run `σ`
that logged `x`, enters a block that defines `x` by a call, then the error `x` holds
afterwards is not the one `σ` logged. This is the ground truth the fresh-value rule
stands on: the walk's `redefined` check does not guess. -/
theorem fresh_new (hwf : WF P) {A σ : List BlockId} (htr : Trail P (A ++ σ)) {q : BlockId}
    {blk : Block} {x : ValId} (hq : q ∈ A) (hb : P.block? q = some blk)
    (hc : x ∈ blk.callDsts) {id : Ident} (hv : P.val σ x = some id) :
    P.val (A ++ σ) x ≠ some id := by
  obtain ⟨m, hm, hv'⟩ := val_call_prefix hwf hb hc A σ htr hq
  intro h
  rw [hv'] at h
  have h2 : id = (x, m) := (Option.some.inj h).symm
  have h3 := val_lt σ x id hv
  subst h2
  simp only at h3
  omega

/-! ## Counting the walk -/

theorem foldl_count_ge {α : Type} (f : Nat → α → Nat) (hf : ∀ a s, a ≤ f a s) :
    ∀ (ss : List α) (a : Nat), a ≤ ss.foldl f a := by
  intro ss
  induction ss with
  | nil => intro a; exact Nat.le_refl _
  | cons s ss ih => intro a; exact Nat.le_trans (hf a s) (ih (f a s))

/-- The count is never less than what was counted, and when it is within the cap it is exact:
what was counted, and the blocks the walk enters. -/
private theorem countWalks_spec (P : Prog) (ex : List (BlockId × BlockId)) (b : BlockId) (cap : Nat) :
    ∀ (n : Nat) (steps : List BlockId) (acc : Nat), acc ≤ P.countWalks ex b cap n steps acc ∧
      (P.countWalks ex b cap n steps acc ≤ cap →
        P.countWalks ex b cap n steps acc = acc + (P.walksIn ex b n steps).length) := by
  intro n
  induction n with
  | zero => intro steps acc; simp [Prog.countWalks, Prog.walksIn]
  | succ n ih =>
    intro steps acc
    unfold Prog.countWalks Prog.walksIn
    by_cases hc : cap < acc
    · simp only [hc, ite_true]
      refine ⟨Nat.le_refl _, fun h => absurd h (by omega)⟩
    · simp only [hc, ite_false]
      -- the successors, one after another
      have key : ∀ (ss : List BlockId) (a : Nat),
          a ≤ ss.foldl (fun a s => if s == b || steps.contains s then a
            else P.countWalks ex b cap n (s :: steps) a) a ∧
          (ss.foldl (fun a s => if s == b || steps.contains s then a
            else P.countWalks ex b cap n (s :: steps) a) a ≤ cap →
            ss.foldl (fun a s => if s == b || steps.contains s then a
              else P.countWalks ex b cap n (s :: steps) a) a =
            a + (ss.flatMap fun s => if s == b || steps.contains s then []
              else P.walksIn ex b n (s :: steps)).length) := by
        intro ss
        induction ss with
        | nil => intro a; simp
        | cons s ss ihs =>
          intro a
          simp only [List.foldl_cons, List.flatMap_cons, List.length_append]
          by_cases hs : (s == b || steps.contains s) = true
          · simp only [hs, ite_true, List.length_nil, Nat.zero_add]
            exact ihs a
          · have hs' : (s == b || steps.contains s) = false := by simpa using hs
            simp only [hs', Bool.false_eq_true, ite_false]
            obtain ⟨h1, h2⟩ := ih (s :: steps) a
            obtain ⟨h3, h4⟩ := ihs (P.countWalks ex b cap n (s :: steps) a)
            refine ⟨Nat.le_trans h1 h3, fun h => ?_⟩
            have h5 := h4 h
            have h6 := h2 (Nat.le_trans h3 h)
            omega
      obtain ⟨k1, k2⟩ := key (P.walkSuccs ex (steps.headD b)) (acc + 1)
      refine ⟨by omega, fun h => ?_⟩
      have := k2 h
      simp only [List.length_cons]
      omega

theorem withinBudgetB_sound {P : Prog} {B : Nat} (h : P.withinBudgetB B = true) :
    P.withinBudget B = true := by
  unfold Prog.withinBudgetB at h
  unfold Prog.withinBudget
  rw [List.all_eq_true] at h ⊢
  intro s hs
  obtain ⟨b, i, v⟩ := s
  have := h (b, i, v) hs
  simp only [decide_eq_true_eq] at this ⊢
  unfold Prog.cost
  have hspec := (countWalks_spec P (P.exits b) b B P.n [] 0).2 this
  omega

/-! ## The walk that gives up

The walk of a log call enters at most `checkMaxSteps` blocks. A report it prints holds like
any other, since it is a report of the unbounded walk; and when no walk of the program is
given up, the two are the same. -/

private theorem reportIn_take {fresh : Bool} {ws : List (List BlockId)} (B : Nat) {b i : Nat}
    {v : ValId} {r : Report} (h : P.reportIn fresh (ws.take B) b i v = some r) :
    P.reportIn fresh ws b i v = some r := by
  unfold Prog.reportIn at h ⊢
  rw [← List.take_append_drop B ws, List.findSome?_append, h]
  rfl

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem reportsWithin_sound {B : Nat} {r : Report} (hr : r ∈ P.reportsWithin B) :
    r ∈ P.reports := by
  unfold Prog.reportsWithin at hr
  unfold Prog.reports Prog.reportsWith
  rw [List.mem_filterMap] at hr ⊢
  obtain ⟨s, hs, hr⟩ := hr
  exact ⟨s, hs, reportIn_take B hr⟩

/-- **The step budget.** A report that the analyzer prints after its walk entered at most
`B` blocks holds on every run, whether or not other walks were given up. -/
theorem sound_within (hwf : WF P) {B : Nat} {r : Report} (hr : r ∈ P.reportsWithin B)
    {σ : List BlockId} (hσ : Trail P σ) (hb : σ.head? = some r.site.1) :
    Trail P (r.steps ++ σ) ∧ P.Same σ (r.steps ++ σ) r.logged :=
  sound hwf (reportsWithin_sound hr) hσ hb

/-- With no walk given up, the budget loses nothing: the analyzer prints the reports of the
model. This is the hypothesis a claim about the Go analyzer needs. A log call whose walk
would enter more blocks than the budget is not reported, and `withinBudget` says no log
call is in that case. -/
theorem reportsWithin_eq {B : Nat} (h : P.withinBudget B = true) :
    P.reportsWithin B = P.reports := by
  unfold Prog.reportsWithin Prog.reports Prog.reportsWith
  apply filterMap_congr_mem
  intro s hs
  obtain ⟨b, i, v⟩ := s
  have hc : P.cost b ≤ B := by
    have := (List.all_eq_true.mp h) (b, i, v) (List.mem_filter.mp hs).1
    simpa using this
  show P.reportWithin B b i v = P.reportWith true true b i v
  unfold Prog.reportWithin Prog.reportWith
  simp only [ite_true]
  have hc' : (P.walksIn (P.exits b) b P.n []).length ≤ B := hc
  rw [List.take_of_length_le hc']

end ErrLogReturn
