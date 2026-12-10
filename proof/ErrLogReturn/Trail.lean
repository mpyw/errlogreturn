import ErrLogReturn.Walk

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

theorem Trail.last {τ : List BlockId} (h : Trail P τ) : τ.getLast? = some 0 := by
  induction h with
  | entry => rfl
  | @step p t τ h _ ih =>
    cases τ with
    | nil => simpa using ih
    | cons q τ => simpa [List.getLast?_cons] using ih

/-- A trail goes down: each block is later than the one before it. -/
theorem Trail.pairwise (hf : ∀ p t, t ∈ P.succs p → p < t) {τ : List BlockId}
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
theorem walks_trail {σ : List BlockId} {b : BlockId} (hσ : σ.head? = some b) :
    ∀ (n : Nat) (steps : List BlockId), Trail P (steps ++ σ) →
      ∀ steps' ∈ P.walks b n steps, Trail P (steps' ++ σ) := by
  intro n
  induction n with
  | zero =>
    intro steps h steps' hm
    simp [Prog.walks] at hm
    subst hm; exact h
  | succ n ih =>
    intro steps h steps' hm
    simp only [Prog.walks, List.mem_cons, List.mem_flatMap] at hm
    rcases hm with rfl | ⟨s, hs, hm⟩
    · exact h
    · apply ih (s :: steps) _ steps' hm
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

/-- Every walk of the right length is among the walks listed. -/
theorem walks_complete (b : BlockId) : ∀ (n : Nat) (ext steps0 : List BlockId) (f : Nat),
    ext.length = n → n ≤ f → Trail P (ext ++ steps0 ++ [b]) →
      ext ++ steps0 ∈ P.walks b f steps0 := by
  intro n
  induction n with
  | zero =>
    intro ext steps0 f hl _ _
    have : ext = [] := List.length_eq_zero_iff.mp hl
    subst this
    cases f <;> simp [Prog.walks]
  | succ n ih =>
    intro ext steps0 f hl hle h
    obtain ⟨ext', e, rfl⟩ : ∃ ext' e, ext = ext' ++ [e] := by
      rcases List.eq_nil_or_concat ext with h0 | ⟨L, e, h0⟩
      · subst h0; simp at hl
      · exact ⟨L, e, by simpa using h0⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hl; omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have h' : Trail P (ext' ++ (e :: steps0) ++ [b]) := by simpa using h
    have hsub : Trail P (e :: (steps0 ++ [b])) := by
      have : ext' ++ [e] ++ steps0 ++ [b] = ext' ++ (e :: (steps0 ++ [b])) := by simp
      rw [this] at h
      exact h.suffix (by simp)
    have hmem := ih ext' (e :: steps0) f (by omega) (by omega) h'
    simp only [Prog.walks, List.mem_cons, List.mem_flatMap]
    right
    refine ⟨e, ?_, by simpa using hmem⟩
    cases steps0 with
    | nil => simpa using hsub.succ
    | cons x xs => simpa using hsub.succ

/-- Every run is among the trails listed. -/
theorem Trail.mem_trails (hn : 0 < P.n) (hf : ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n)
    {τ : List BlockId} (h : Trail P τ) : τ ∈ P.trails := by
  have hlast := h.last
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  obtain ⟨t, τ', rfl⟩ : ∃ t τ', τ = t :: τ' := by
    cases τ with
    | nil => simp at hlast
    | cons t τ' => exact ⟨t, τ', rfl⟩
  have hlen := Trail.length_le (fun p t hs => (hf p t hs).1) h
  have hlt : @LT.lt Nat _ t P.n := h.lt_n hn hf
  unfold Prog.trails
  rw [List.mem_map]
  refine ⟨ys, ?_, hys.symm⟩
  have hc := walks_complete (P := P) 0 ys.length ys [] P.n rfl ?_ (by simpa [← hys] using h)
  · simpa using hc
  · rw [hys] at hlen
    simp at hlen
    omega

/-- Every block is entered by some run. -/
theorem Trail.exists (hf : ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n)
    (hr : ∀ t, 0 < t → t < P.n → ∃ p, t ∈ P.succs p) :
    ∀ t, t < P.n → ∃ τ, Trail P (t :: τ) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact ⟨[], Trail.entry⟩
    · obtain ⟨p, hp⟩ := hr t hpos ht
      obtain ⟨τ, hτ⟩ := ih p (hf p t hp).1 (Nat.lt_trans (hf p t hp).1 ht)
      exact ⟨p :: τ, hτ.step hp⟩

end ErrLogReturn
