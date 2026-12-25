import ErrLogReturn.Walk
import ErrLogReturn.Wf

/-!
# Runs and walks

Facts about the trails of a program and the walks that extend them, from the shape of
the edges alone: every edge goes to a later block.
-/

namespace ErrLogReturn

variable {P : Prog}

theorem Trail.tail {t p : BlockId} {τ : List BlockId} (h : Trail P (t :: p :: τ)) :
    Trail P (p :: τ) := by
  cases h with
  | step h _ => exact h

theorem Trail.succ {t p : BlockId} {τ : List BlockId} (h : Trail P (t :: p :: τ)) :
    t ∈ P.succs p := by
  cases h with
  | step _ h => exact h

theorem Trail.suffix {A B : List BlockId} (h : Trail P (A ++ B)) (hB : B ≠ []) : Trail P B := by
  induction A with
  | nil => simpa using h
  | cons a A ih =>
    apply ih
    cases A with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b B => exact h.tail
    | cons a' A => exact h.tail

/-- A trail goes down: each block is later than the one before it. -/
private theorem Trail.pairwise (hf : ∀ p t, t ∈ P.succs p → p < t) {τ : List BlockId}
    (h : Trail P τ) : τ.Pairwise (fun a b => b < a) := by
  induction h with
  | entry => simp
  | @step p t τ h hs ih =>
    refine List.Pairwise.cons ?_ ih
    intro x hx
    have hp := hf p t hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact Nat.lt_trans ((List.pairwise_cons.mp ih).1 x hx) hp

theorem Trail.nodup (hf : ∀ p t, t ∈ P.succs p → p < t) {τ : List BlockId}
    (h : Trail P τ) : τ.Nodup :=
  (h.pairwise hf).imp fun h => Nat.ne_of_gt h

/-- A trail ends at a block at most as many blocks above the entry as it has steps. -/
theorem Trail.length_le (hf : ∀ p t, t ∈ P.succs p → p < t) {t : BlockId} {τ : List BlockId}
    (h : Trail P (t :: τ)) : (t :: τ).length ≤ t + 1 := by
  generalize hs : t :: τ = s at h
  induction h generalizing t τ with
  | entry => simp at hs; simp [hs]
  | @step p t' τ' h hs' ih =>
    have := ih (t := p) (τ := τ') rfl
    have hp : (p : Nat) < t' := hf p t' hs'
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp at this ⊢
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt this hp)

theorem Trail.lt_n (hn : 0 < P.n) (hf : ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n)
    {t : BlockId} {τ : List BlockId} (h : Trail P (t :: τ)) : t < P.n := by
  generalize hs : t :: τ = s at h
  induction h generalizing t τ with
  | entry => simp at hs; simp [hs]; exact hn
  | @step p t' τ' h hs' ih =>
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact (hf p _ hs').2

/-- A walk is a path: from a run that has entered `b`, each step of a walk follows an
edge, so the blocks it enters extend the run. -/
theorem walks_trail {σ : List BlockId} {b : BlockId} (ex : List (BlockId × BlockId))
    (hσ : σ.head? = some b) :
    ∀ (n : Nat) (steps : List BlockId), Trail P (steps ++ σ) →
      ∀ steps' ∈ P.walksIn ex b n steps, Trail P (steps' ++ σ) := by
  intro n
  induction n with
  | zero =>
    intro steps h steps' hm
    simp [Prog.walksIn] at hm
    subst hm; exact h
  | succ n ih =>
    intro steps h steps' hm
    simp only [Prog.walksIn, List.mem_cons, List.mem_flatMap, Prog.walkSuccs, List.mem_filter] at hm
    rcases hm with rfl | ⟨s, ⟨hs, _⟩, hm⟩
    · exact h
    · by_cases hc : (s == b || steps.contains s) = true
      · simp only [hc, ↓reduceIte, List.not_mem_nil] at hm
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm
        apply ih (s :: steps) _ steps' hm
        cases steps with
        | nil =>
          cases σ with
          | nil => simp at hσ
          | cons q σ' =>
            simp at hσ; subst hσ
            simp at hs
            exact Trail.step (by simpa using h) hs
        | cons x xs =>
          simp at hs
          exact Trail.step (by simpa using h) hs

end ErrLogReturn
