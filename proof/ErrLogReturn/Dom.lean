import ErrLogReturn.Model

/-!
# Reaching and dominating

A graph with cycles has no order of the blocks to recurse over, so what a block can reach
and what must come before it is decided by a closure: the blocks reached from a start in
`n` rounds, and a check that the set is closed under the edges. A set that passes the check
holds every block that a path from the start can reach, so a block outside it is not
reached. `domB` and `cannotReach` answer `true` only on such a proof.

`Trail.last` and `Trail.step` belong to `Model.lean`; the lemmas here only read them.
-/

namespace ErrLogReturn

variable {P : Prog}

/-- `t` is reached from `s` along edges, without entering `q`. -/
inductive Reach (P : Prog) (q : Option BlockId) (s : BlockId) : BlockId → Prop where
  | refl : some s ≠ q → Reach P q s s
  | step {a t : BlockId} : Reach P q s a → t ∈ P.succs a → some t ≠ q → Reach P q s t

/-- One round: every block that an edge from the set leads to, except `q`. -/
def Prog.stepR (P : Prog) (q : Option BlockId) (R : List BlockId) : List BlockId :=
  R ++ ((R.flatMap P.succs).filter fun t => some t != q && !R.contains t).eraseDups

def Prog.iterR (P : Prog) (q : Option BlockId) : Nat → List BlockId → List BlockId
  | 0, R => R
  | k + 1, R => P.iterR q k (P.stepR q R)

/-- The blocks reached from `s` in `n` rounds, without entering `q`. -/
def Prog.reachSet (P : Prog) (s : BlockId) (q : Option BlockId) : List BlockId :=
  P.iterR q P.n (if some s == q then [] else [s])

/-- Every edge from the set goes into the set, or to `q`. -/
def Prog.closedB (P : Prog) (q : Option BlockId) (R : List BlockId) : Bool :=
  R.all fun s => (P.succs s).all fun t => some t == q || R.contains t

/-- The blocks reached from `s` without entering `q`, when the rounds reached a closed set. -/
def Prog.closure (P : Prog) (s : BlockId) (q : Option BlockId) : Option (List BlockId) :=
  if P.closedB q (P.reachSet s q) then some (P.reachSet s q) else none

private theorem iterR_sub (q : Option BlockId) : ∀ (k : Nat) (R : List BlockId) {t : BlockId},
    t ∈ R → t ∈ P.iterR q k R := by
  intro k
  induction k with
  | zero => intro R t h; exact h
  | succ k ih =>
    intro R t h
    exact ih _ (by unfold Prog.stepR; exact List.mem_append_left _ h)

private theorem iterR_reach (q : Option BlockId) (s : BlockId) :
    ∀ (k : Nat) (R : List BlockId), (∀ x ∈ R, Reach P q s x) →
      ∀ x ∈ P.iterR q k R, Reach P q s x := by
  intro k
  induction k with
  | zero => intro R h x hx; exact h x hx
  | succ k ih =>
    intro R h x hx
    refine ih _ ?_ x hx
    intro y hy
    unfold Prog.stepR at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h y hy
    · rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at hy
      obtain ⟨⟨a, ha, hya⟩, hcond⟩ := hy
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcond
      exact Reach.step (h a ha) hya hcond.1

theorem reachSet_reach (s : BlockId) (q : Option BlockId) :
    ∀ x ∈ P.reachSet s q, Reach P q s x := by
  intro x hx
  unfold Prog.reachSet at hx
  refine iterR_reach q s P.n _ ?_ x hx
  intro y hy
  by_cases h : some s == q
  · simp [h] at hy
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    exact Reach.refl (by simpa using h)

private theorem reach_mem_closed (q : Option BlockId) {R : List BlockId} (hc : P.closedB q R = true)
    {s : BlockId} (hs : s ∈ R) : ∀ {t : BlockId}, Reach P q s t → t ∈ R := by
  intro t h
  induction h with
  | refl _ => exact hs
  | @step a t' _ hst hq ih =>
    unfold Prog.closedB at hc
    have h1 := (List.all_eq_true.mp hc) a ih
    have h2 := (List.all_eq_true.mp h1) t' hst
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · first | exact absurd h2 hq | exact absurd h2.symm hq
    · exact h2

/-- Blocks on every path from the entry to `t`. -/
def Prog.Dom (P : Prog) (q t : BlockId) : Prop :=
  ∀ τ, Trail P (t :: τ) → q ∈ t :: τ

theorem Trail.last {τ : List BlockId} (h : Trail P τ) : τ.getLast? = some 0 := by
  induction h with
  | entry => rfl
  | @step p t τ h _ ih =>
    cases τ with
    | nil => simpa using ih
    | cons q τ => simpa [List.getLast?_cons] using ih

private theorem Trail.zero_mem {τ : List BlockId} (h : Trail P τ) : 0 ∈ τ :=
  List.mem_of_getLast? h.last

/-- `q` dominates `t`, decided: `t` is `q`, or every path to it passes `q`, because no path
that avoids `q` reaches `t` (`closure`). -/
def Prog.domB (P : Prog) (q t : BlockId) : Bool :=
  t == q || q == 0 ||
    match P.closure 0 (some q) with
    | some R => !R.contains t
    | none => false

theorem Prog.domB_sound {q t : BlockId} (h : P.domB q t = true) : P.Dom q t := by
  intro τ hτ
  unfold Prog.domB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · subst h; exact (List.mem_cons_self ..)
  · subst h; exact hτ.zero_mem
  · refine Classical.byContradiction fun hq => ?_
    cases hcl : P.closure 0 (some q) with
    | none => simp [hcl] at h
    | some R =>
      simp only [hcl, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      have hq0 : (0 : Nat) ≠ q := by
        intro h0; subst h0; exact hq hτ.zero_mem
      have hreach : ∀ ρ, Trail P ρ → q ∉ ρ → ∀ x ∈ ρ.head?, Reach P (some q) 0 x := by
        intro ρ hρ
        induction hρ with
        | entry =>
          intro hqρ x hx
          simp at hx; subst hx
          exact Reach.refl (by simpa using hq0)
        | @step p t' ρ' _ hs ih =>
          intro hqρ x hx
          simp at hx; subst hx
          have hq' : q ∉ p :: ρ' := fun hm => hqρ (List.mem_cons_of_mem _ hm)
          refine Reach.step (ih hq' p (by simp)) hs ?_
          intro hqt; exact hqρ (by simp at hqt; simp [hqt])
      have hr := hreach (t :: τ) hτ hq t (by simp)
      unfold Prog.closure at hcl
      split at hcl
      · rename_i hcb
        simp only [Option.some.injEq] at hcl
        subst hcl
        have h0 : (0 : Nat) ∈ P.reachSet 0 (some q) := by
          unfold Prog.reachSet
          apply iterR_sub
          have : ¬ ((some 0 : Option Nat) == some q) = true := by simpa using hq0
          simp [this]
        exact h (reach_mem_closed (some q) hcb h0 hr)
      · simp at hcl

/-- `b` cannot be reached from `a`, decided. -/
def Prog.cannotReach (P : Prog) (a b : BlockId) : Bool :=
  match P.closure a none with
  | some R => !R.contains b
  | none => false

theorem Prog.cannotReach_sound {a b : BlockId} (h : P.cannotReach a b = true) :
    ¬ Reach P none a b := by
  intro hr
  unfold Prog.cannotReach at h
  cases hcl : P.closure a none with
  | none => simp [hcl] at h
  | some R =>
    simp only [hcl, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    unfold Prog.closure at hcl
    split at hcl
    · rename_i hcb
      simp only [Option.some.injEq] at hcl
      subst hcl
      have ha : a ∈ P.reachSet a none := by
        unfold Prog.reachSet
        apply iterR_sub
        simp
      exact h (reach_mem_closed none hcb ha hr)
    · simp at hcl

/-- Every block of a run reaches the run's latest block. -/
theorem Trail.mem_reach {τ : List BlockId} {t : BlockId} (h : Trail P (t :: τ)) :
    ∀ q ∈ t :: τ, Reach P none q t := by
  generalize hs : t :: τ = s at h
  induction h generalizing t τ with
  | entry =>
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    intro q hq; simp at hq; subst hq; exact Reach.refl (by simp)
  | @step p t' τ' h hs' ih =>
    simp at hs; obtain ⟨rfl, rfl⟩ := hs
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Reach.refl (by simp)
    · exact Reach.step (ih rfl q hq) hs' (by simp)

/-- A path from `a` that avoids nothing extends by an edge. -/
theorem Reach.trans {a b c : BlockId} (h1 : Reach P none a b) (h2 : Reach P none b c) :
    Reach P none a c := by
  induction h2 with
  | refl _ => exact h1
  | step _ hs hq ih => exact Reach.step ih hs hq

/-- The blocks that `reachSet` finds from the entry are entered by some run. -/
theorem Reach.trail {t : BlockId} (h : Reach P none 0 t) : ∃ τ, Trail P (t :: τ) := by
  induction h with
  | refl _ => exact ⟨[], Trail.entry⟩
  | step _ hs _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨_, hτ.step hs⟩

end ErrLogReturn
