import ErrLogReturn.Trail

/-!
# What `wfB` decides

`wfB_sound` is the bridge for every theorem that assumes `WF P`: a program that passes
the decidable check meets the assumption. The lemmas before it read a value off a trail,
and the ones after it say that every use of a well-formed program holds a value on every
run.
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

theorem block_of_lt {t : BlockId} (h : t < P.n) : ∃ blk, P.block? t = some blk := by
  exact ⟨P.blocks[t]'h, List.getElem?_eq_getElem h⟩

theorem Phi.edge_mem {φ : Phi} {p e : BlockId} (h : φ.edge p = some e) : (p, e) ∈ φ.edges := by
  unfold Phi.edge at h
  cases hf : φ.edges.find? (·.1 == p) with
  | none => simp [hf] at h
  | some pr =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : pr.1 = p := by simpa using List.find?_some hf
    obtain ⟨a, b⟩ := pr
    simp only at h h2
    subst h; subst h2
    exact h1

/-! ## Reading a value off a trail -/

theorem Block.mem_defs_phi {blk : Block} {φ : Phi} (h : φ ∈ blk.phis) : φ.dst ∈ blk.defs := by
  unfold Block.defs
  exact List.mem_append_left _ (List.mem_map.mpr ⟨φ, h, rfl⟩)

theorem Block.mem_defs_call {blk : Block} {x : ValId} (h : x ∈ blk.callDsts) : x ∈ blk.defs := by
  unfold Block.defs
  exact List.mem_append_right _ h

theorem val_call {q : BlockId} {τ : List BlockId} {blk : Block} {x : ValId}
    (hb : P.block? q = some blk) (hc : x ∈ blk.callDsts) :
    P.val (q :: τ) x = some (x, τ.length) := by
  simp [Prog.val, hb, hc]

theorem val_phi {q p : BlockId} {τ : List BlockId} {blk : Block} {x : ValId} {φ : Phi}
    (hb : P.block? q = some blk) (hc : x ∉ blk.callDsts)
    (hf : blk.phis.find? (·.dst == x) = some φ) :
    P.val (q :: p :: τ) x = (φ.edge p).bind (P.val (p :: τ)) := by
  simp [Prog.val, hb, hc, hf]

theorem val_other {q : BlockId} {τ : List BlockId} {blk : Block} {x : ValId}
    (hb : P.block? q = some blk) (hc : x ∉ blk.callDsts)
    (hf : blk.phis.find? (·.dst == x) = none) : P.val (q :: τ) x = P.val τ x := by
  simp [Prog.val, hb, hc, hf]

theorem find_phi_dst {blk : Block} {x : ValId} {φ : Phi}
    (hf : blk.phis.find? (·.dst == x) = some φ) : φ ∈ blk.phis ∧ φ.dst = x :=
  ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem find_phi_none {blk : Block} {x : ValId}
    (hf : blk.phis.find? (·.dst == x) = none) : ∀ φ ∈ blk.phis, φ.dst ≠ x := by
  intro φ hφ hd
  have := List.find?_eq_none.mp hf φ hφ
  simp [hd] at this

/-! ## Deciding well-formedness -/

theorem defBlock_spec {x : ValId} {q : BlockId} (h : P.defBlock x = some q) :
    ∃ blk, P.block? q = some blk ∧ x ∈ blk.defs := by
  unfold Prog.defBlock at h
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  rw [List.mem_range] at hm
  obtain ⟨blk, hb⟩ := block_of_lt hm
  rw [hb] at hs
  exact ⟨blk, hb, by simpa using hs⟩

theorem definedAt_spec {x : ValId} {t : BlockId} (h : P.definedAt x t = true) :
    ∃ q blk, P.block? q = some blk ∧ x ∈ blk.defs ∧ P.Dom q t := by
  unfold Prog.definedAt at h
  cases hd : P.defBlock x with
  | none => simp [hd] at h
  | some q =>
    simp only [hd] at h
    obtain ⟨blk, hb, hx⟩ := defBlock_spec hd
    exact ⟨q, blk, hb, hx, Prog.domB_sound h⟩

theorem wfB_sound (h : P.wfB = true) : WF P := by
  unfold Prog.wfB Prog.wfCore at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hed⟩, hre⟩, _⟩, hen⟩, hph⟩, hun⟩, _⟩, hus⟩, hsc⟩ := h
  have hn' : 0 < P.n := Nat.pos_of_ne_zero hn
  have hedge : ∀ p t, t ∈ P.succs p → t < P.n ∧ t ≠ 0 := by
    intro p t ht
    by_cases hp : p < P.n
    · have := (List.all_eq_true.mp hed) p (List.mem_range.mpr hp)
      have := (List.all_eq_true.mp this) t ht
      simpa using this
    · rw [succs_of_not_lt hp] at ht; simp at ht
  have hblk : ∀ {t : BlockId} {blk : Block}, P.block? t = some blk →
      t ∈ List.range P.n := fun hb => List.mem_range.mpr (block_lt hb)
  refine ⟨hn', fun p t ht => (hedge p t ht).1, fun p h0 => (hedge p 0 h0).2 rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro blk hb
    unfold Prog.checkEntry at hen
    rw [hb] at hen
    simpa using hen
  · intro t ht
    have := (List.all_eq_true.mp hre) t (List.mem_range.mpr ht)
    exact (reachSet_reach 0 none t (by simpa using this)).trail
  · intro q q' blk blk' x hq hq' hx hx'
    have := (List.all_eq_true.mp hun) q (hblk hq)
    rw [hq] at this
    simp only [Bool.and_eq_true] at this
    have h2 := (List.all_eq_true.mp this.2) q' (hblk hq')
    rw [hq'] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact h2
    · have := (List.all_eq_true.mp h2) x hx
      simp [hx'] at this
  · intro q blk φ hq hφ
    have := (List.all_eq_true.mp hun) q (hblk hq)
    rw [hq] at this
    simp only [Bool.and_eq_true] at this
    have := (List.all_eq_true.mp this.1) φ hφ
    simpa using this
  · intro t blk φ p hb hφ hs
    have := (List.all_eq_true.mp hph) t (hblk hb)
    rw [hb] at this
    have h1 := (List.all_eq_true.mp this) φ hφ
    simp only [Bool.and_eq_true] at h1
    have hp : p ∈ P.preds t := by
      have hpn : p < P.n := by
        refine Classical.byContradiction fun hp => ?_
        rw [succs_of_not_lt hp] at hs; simp at hs
      simp [Prog.preds, hpn, hs]
    have := (List.all_eq_true.mp h1.2) p hp
    exact Option.isSome_iff_exists.mp this
  · intro t blk φ p e hb hφ he
    have := (List.all_eq_true.mp hus) t (hblk hb)
    rw [hb] at this
    simp only [Bool.and_eq_true] at this
    have h1 := (List.all_eq_true.mp this.1.1) φ hφ
    exact definedAt_spec ((List.all_eq_true.mp h1) (p, e) he)
  · intro t blk a hb hl
    have := (List.all_eq_true.mp hus) t (hblk hb)
    rw [hb] at this
    simp only [Bool.and_eq_true] at this
    have h1 := (List.all_eq_true.mp this.1.2) _ hl
    exact definedAt_spec h1
  · intro t blk a hb hl
    have := (List.all_eq_true.mp hus) t (hblk hb)
    rw [hb] at this
    simp only [Bool.and_eq_true] at this
    have h1 := (List.all_eq_true.mp this.1.2) _ hl
    exact definedAt_spec h1
  · intro t blk g args dst a hb hl ha
    have := (List.all_eq_true.mp hus) t (hblk hb)
    rw [hb] at this
    simp only [Bool.and_eq_true] at this
    have h1 := (List.all_eq_true.mp this.1.2) _ hl
    exact definedAt_spec ((List.all_eq_true.mp h1) a ha)
  · intro t blk a hb hr
    have := (List.all_eq_true.mp hus) t (hblk hb)
    rw [hb] at this
    simp only [Bool.and_eq_true] at this
    have h1 := this.2
    rw [hr] at h1
    exact definedAt_spec h1
  · intro t blk φ p e q blk' φ' hb hφ he hq hφ' hd
    have := (List.all_eq_true.mp hsc) t (hblk hb)
    rw [hb] at this
    have h1 := (List.all_eq_true.mp this) φ hφ
    have h2 := (List.all_eq_true.mp h1) (p, e) he
    have h3 := (List.all_eq_true.mp h2) q (hblk hq)
    rw [hq] at h3
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
    have hany : (blk'.phis.any (·.dst == e)) = true := by
      rw [List.any_eq_true]
      exact ⟨φ', hφ', by simpa using hd⟩
    rcases h3 with (h3 | h3) | h3
    · rw [hany] at h3; simp at h3
    · exact fun ⟨hr, _⟩ => Prog.cannotReach_sound h3 hr
    · exact fun ⟨_, hr⟩ => Prog.cannotReach_sound h3 hr

/-! ## Every use holds a value -/

/-- A value that a block of the run defines holds an error on the run. -/
theorem WF.val_ne_none (hwf : WF P) : ∀ {τ : List BlockId}, Trail P τ →
    ∀ q blk x, P.block? q = some blk → x ∈ blk.defs → q ∈ τ → P.val τ x ≠ none := by
  intro τ hτ
  induction hτ with
  | entry =>
    intro q blk x hb hx hq
    have hq0 : q = 0 := by simpa using hq
    subst hq0
    have hph := hwf.entryPhis blk hb
    have hc : x ∈ blk.callDsts := by
      unfold Block.defs at hx
      rw [hph] at hx
      simpa using hx
    rw [val_call hb hc]; simp
  | @step p t τ' hp hs ih =>
    intro q blk x hb hx hq
    obtain ⟨bt, hbt⟩ := block_of_lt (hwf.edges p t hs)
    by_cases hc : x ∈ bt.callDsts
    · rw [val_call hbt hc]; simp
    · cases hf : bt.phis.find? (·.dst == x) with
      | none =>
        rw [val_other hbt hc hf]
        have hqt : q ≠ t := by
          intro hqt
          subst hqt
          have hbb : blk = bt := Option.some.inj (hb.symm.trans hbt)
          subst hbb
          unfold Block.defs at hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨φ, hφ, hd⟩ := List.mem_map.mp hx
            exact find_phi_none hf φ hφ hd
          · exact hc hx
        exact ih q blk x hb hx (by
          rcases List.mem_cons.mp hq with h | h
          · exact absurd h hqt
          · exact h)
      | some φ =>
        obtain ⟨hφ, hd⟩ := find_phi_dst hf
        have hcx : x ∉ bt.callDsts := hc
        rw [val_phi hbt hcx hf]
        obtain ⟨e, he⟩ := hwf.phiEdges t bt φ p hbt hφ hs
        rw [he]
        obtain ⟨q', blk', hb', hx', hdom⟩ := hwf.operandDom t bt φ p e hbt hφ (Phi.edge_mem he)
        exact ih q' blk' e hb' hx' (hdom _ hp)

/-- A log call of a block that a run is in reads a value that the run holds. -/
theorem WF.val_log (hwf : WF P) {τ : List BlockId} (hτ : Trail P τ) {b : BlockId} {blk : Block}
    {a : ValId} (hb : τ.head? = some b) (hblk : P.block? b = some blk)
    (hl : Instr.log a ∈ blk.body) : P.val τ a ≠ none := by
  obtain ⟨q, blk', hq, hx, hdom⟩ := hwf.logDom b blk a hblk hl
  cases τ with
  | nil => simp at hb
  | cons y τ' =>
    simp at hb; subst hb
    exact hwf.val_ne_none hτ q blk' a hq hx (hdom _ hτ)

/-- A call of the function itself in a block that a run is in reads a value that the run
holds. -/
theorem WF.val_callSelf (hwf : WF P) {τ : List BlockId} (hτ : Trail P τ) {b : BlockId} {blk : Block}
    {a : ValId} (hb : τ.head? = some b) (hblk : P.block? b = some blk)
    (hl : Instr.callSelf a ∈ blk.body) : P.val τ a ≠ none := by
  obtain ⟨q, blk', hq, hx, hdom⟩ := hwf.callSelfDom b blk a hblk hl
  cases τ with
  | nil => simp at hb
  | cons y τ' =>
    simp at hb; subst hb
    exact hwf.val_ne_none hτ q blk' a hq hx (hdom _ hτ)

/-- An argument of a call of another function, in a block that a run is in, is a value that the
run holds. -/
theorem WF.val_callFn (hwf : WF P) {τ : List BlockId} (hτ : Trail P τ) {b : BlockId} {blk : Block}
    {g : Nat} {args : List ValId} {dst : Option ValId} {a : ValId} (hb : τ.head? = some b)
    (hblk : P.block? b = some blk) (hl : Instr.callFn g args dst ∈ blk.body) (ha : a ∈ args) :
    P.val τ a ≠ none := by
  obtain ⟨q, blk', hq, hx, hdom⟩ := hwf.callFnDom b blk g args dst a hblk hl ha
  cases τ with
  | nil => simp at hb
  | cons y τ' =>
    simp at hb; subst hb
    exact hwf.val_ne_none hτ q blk' a hq hx (hdom _ hτ)

/-- The return that a run ends in reads a value that the run holds. -/
theorem WF.val_ret (hwf : WF P) {τ : List BlockId} (hτ : Trail P τ) {w : ValId}
    (hr : P.returns τ = some w) : P.val τ w ≠ none := by
  cases τ with
  | nil => simp [Prog.returns] at hr
  | cons b τ' =>
    unfold Prog.returns at hr
    dsimp only at hr
    cases hb : P.block? b with
    | none => simp [hb] at hr
    | some blk =>
      rw [hb] at hr
      rcases blk with ⟨ph, bd, tm, cd, cs⟩
      cases tm with
      | jump t => simp at hr
      | branch y n => simp at hr
      | ret a =>
        cases a with
        | none => simp at hr
        | some a =>
          have : a = w := by simpa using hr
          subst this
          obtain ⟨q, blk', hq, hx, hdom⟩ := hwf.retDom b _ a hb rfl
          exact hwf.val_ne_none hτ q blk' a hq hx (hdom _ hτ)

end ErrLogReturn
