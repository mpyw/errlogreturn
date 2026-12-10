import ErrLogReturn.Trail

/-!
# What `wfB` decides

`wfB_sound` is the bridge for every theorem that assumes `WF P`: a program that passes
the decidable check meets the assumption.
-/

namespace ErrLogReturn

variable {P : Prog}

theorem block_lt {t : BlockId} {blk : Block} (h : P.block? t = some blk) : t < P.n := by
  unfold Prog.block? at h
  exact (List.getElem?_eq_some_iff.mp h).1

theorem succs_of_not_lt {p : BlockId} (h : ¬ p < P.n) : P.succs p = [] := by
  unfold Prog.succs Prog.block?
  have h' : P.n ≤ p := Nat.not_lt.mp h
  have : P.blocks[p]? = none := List.getElem?_eq_none h'
  simp [this]

theorem wfB_sound (h : P.wfB = true) : WF P := by
  unfold Prog.wfB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hf⟩, hr⟩, _⟩, _⟩, _⟩, hu⟩, _⟩, hv⟩ := h
  have hn' : 0 < P.n := Nat.pos_of_ne_zero hn
  have hfwd : ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n := by
    intro p t ht
    by_cases hp : p < P.n
    · have := (List.all_eq_true.mp hf) p (List.mem_range.mpr hp)
      have := (List.all_eq_true.mp this) t ht
      simpa using this
    · rw [succs_of_not_lt hp] at ht; simp at ht
  have hpred : ∀ t, 0 < t → t < P.n → ∃ p, t ∈ P.succs p := by
    intro t ht0 htn
    have := (List.all_eq_true.mp hr) t (List.mem_range.mpr htn)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    rcases this with h0 | h1
    · omega
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (P.preds t) (List.isEmpty_eq_false_iff.mp h1)
      unfold Prog.preds at hp
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      exact ⟨p, hp.2⟩
  refine ⟨hn', hfwd, hpred, ?_, ?_, ?_⟩
  · intro q q' blk blk' x hq hq' hx hx'
    have hqn := block_lt hq
    have := (List.all_eq_true.mp hu) q (List.mem_range.mpr hqn)
    rw [hq] at this
    simp only [Bool.and_eq_true] at this
    have h2 := (List.all_eq_true.mp this.2) q' (List.mem_range.mpr (block_lt hq'))
    rw [hq'] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact h2
    · have := (List.all_eq_true.mp h2) x hx
      simp [hx'] at this
  · intro q blk φ hq hφ
    have hqn := block_lt hq
    have := (List.all_eq_true.mp hu) q (List.mem_range.mpr hqn)
    rw [hq] at this
    simp only [Bool.and_eq_true] at this
    have := (List.all_eq_true.mp this.1) φ hφ
    simpa using this
  · intro τ hτ
    have hm := hτ.mem_trails hn' hfwd
    have := (List.all_eq_true.mp hv) τ hm
    exact this

end ErrLogReturn
