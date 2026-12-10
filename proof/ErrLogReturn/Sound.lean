import ErrLogReturn.WfSound

/-!
# Soundness of the walk

A report says: after the log call, this path reaches a return that hands back what was
logged. The path is all the walk knows. It starts from the log call, and the runs that got
there differ in everything before it, such as which edge each earlier merge took.
`sound` says the report holds for every one of those runs, not for one.
-/

namespace ErrLogReturn

variable {P : Prog}

/-! ## Reading a value off a trail -/

theorem Block.mem_defs_phi {blk : Block} {φ : Phi} (h : φ ∈ blk.phis) : φ.dst ∈ blk.defs := by
  unfold Block.defs
  exact List.mem_append_left _ (List.mem_map.mpr ⟨φ, h, rfl⟩)

theorem Block.mem_defs_call {blk : Block} {x : ValId} (h : x ∈ blk.callDsts) : x ∈ blk.defs := by
  unfold Block.defs
  exact List.mem_append_right _ h

theorem phiOf_mem {t : BlockId} {x : ValId} {φ : Phi} (h : P.phiOf t x = some φ) :
    ∃ blk, P.block? t = some blk ∧ φ ∈ blk.phis ∧ φ.dst = x := by
  unfold Prog.phiOf at h
  cases hb : P.block? t with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Option.bind_some] at h
    refine ⟨blk, rfl, List.mem_of_find?_eq_some h, ?_⟩
    simpa using List.find?_some h

theorem phiOf_defs {t : BlockId} {x : ValId} {φ : Phi} (h : P.phiOf t x = some φ) :
    ∃ blk, P.block? t = some blk ∧ x ∈ blk.defs := by
  obtain ⟨blk, hb, hm, hd⟩ := phiOf_mem h
  exact ⟨blk, hb, hd ▸ Block.mem_defs_phi hm⟩

/-- A value that holds an error was defined by a block of the run. -/
theorem val_defined {τ : List BlockId} {x id : ValId} (h : P.val τ x = some id) :
    ∃ q ∈ τ, ∃ blk, P.block? q = some blk ∧ x ∈ blk.defs := by
  induction τ with
  | nil => simp [Prog.val] at h
  | cons q τ ih =>
    unfold Prog.val at h
    cases hb : P.block? q with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb] at h
      by_cases hc : blk.callDsts.contains x = true
      · exact ⟨q, List.mem_cons_self .., blk, hb, Block.mem_defs_call (by simpa using hc)⟩
      · simp only [hc] at h
        cases hf : blk.phis.find? (·.dst == x) with
        | some φ =>
          refine ⟨q, List.mem_cons_self .., blk, hb, ?_⟩
          have := Block.mem_defs_phi (List.mem_of_find?_eq_some hf)
          simpa using (by simpa using List.find?_some hf : φ.dst = x) ▸ this
        | none =>
          simp only [hf] at h
          obtain ⟨q', hq', hr⟩ := ih h
          exact ⟨q', List.mem_cons_of_mem _ hq', hr⟩

theorem val_call {q : BlockId} {τ : List BlockId} {blk : Block} {x : ValId}
    (hb : P.block? q = some blk) (hc : x ∈ blk.callDsts) : P.val (q :: τ) x = some x := by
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

/-! ## Tracing a value through the φ-nodes a walk resolved -/

/-- `x` is traced to `u` through the resolved φ-nodes: each resolved one takes the operand
of the edge, and `u` is where nothing resolves. -/
inductive Resolves (res : ValId → Option ValId) : ValId → ValId → Prop where
  | base {x : ValId} : res x = none → Resolves res x x
  | step {x e u : ValId} : res x = some e → Resolves res e u → Resolves res x u

theorem trace_ne_nil {res : ValId → Option ValId} :
    ∀ (n : Nat) (x : ValId) (ch : List ValId), trace res n x = some ch → ch ≠ [] := by
  intro n
  induction n with
  | zero => intro x ch h; simp [trace] at h
  | succ n ih =>
    intro x ch h
    unfold trace at h
    cases hr : res x with
    | none => simp [hr] at h; subst h; simp
    | some e =>
      simp only [hr, Option.map_eq_some_iff] at h
      obtain ⟨ch', _, rfl⟩ := h
      simp

theorem trace_resolves {res : ValId → Option ValId} :
    ∀ (n : Nat) (x : ValId) (ch : List ValId) (u : ValId),
      trace res n x = some ch → ch.getLast? = some u → Resolves res x u := by
  intro n
  induction n with
  | zero => intro x ch u h; simp [trace] at h
  | succ n ih =>
    intro x ch u h hl
    unfold trace at h
    cases hr : res x with
    | none =>
      simp only [hr, Option.some.injEq] at h
      subst h
      simp at hl
      subst hl
      exact Resolves.base hr
    | some e =>
      simp only [hr, Option.map_eq_some_iff] at h
      obtain ⟨ch', hch', rfl⟩ := h
      cases ch' with
      | nil => exact absurd rfl (trace_ne_nil n e _ hch')
      | cons y ys => exact Resolves.step hr (ih e _ u hch' (by simpa using hl))

/-- A φ-node that the walk resolved is one of a block the walk entered. -/
theorem resolved_dst {x e : ValId} {b : BlockId} :
    ∀ (steps : List BlockId), P.resolved (steps ++ [b]) x = some e →
      ∃ t ∈ steps, ∃ φ, P.phiOf t x = some φ := by
  intro steps
  induction steps with
  | nil => intro h; simp [Prog.resolved] at h
  | cons t steps ih =>
    intro h
    cases steps with
    | nil =>
      simp only [List.singleton_append, Prog.resolved] at h
      cases hp : P.phiOf t x with
      | none => simp [hp] at h
      | some φ => exact ⟨t, List.mem_cons_self .., φ, hp⟩
    | cons y ys =>
      simp only [List.cons_append, Prog.resolved] at h
      cases hp : P.phiOf t x with
      | some φ => exact ⟨t, List.mem_cons_self .., φ, hp⟩
      | none =>
        simp only [hp] at h
        obtain ⟨t', ht', hφ⟩ := ih (by simpa using h)
        exact ⟨t', List.mem_cons_of_mem _ ht', hφ⟩

/-- The φ-node of the first block that holds one for `x` decides how the walk resolves
`x`, from the block that follows it. -/
theorem resolved_at {x : ValId} {b t : BlockId} {φ : Phi} {B : List BlockId} :
    ∀ (A : List BlockId), (∀ a ∈ A, P.phiOf a x = none) → P.phiOf t x = some φ →
      P.resolved (A ++ t :: (B ++ [b])) x = φ.edge (B.headD b) := by
  intro A
  induction A with
  | nil =>
    intro _ hφ
    cases B with
    | nil => simp [Prog.resolved, hφ]
    | cons y ys => simp [Prog.resolved, hφ]
  | cons a A ih =>
    intro hA hφ
    have ha := hA a (List.mem_cons_self ..)
    have ih' := ih (fun a' h' => hA a' (List.mem_cons_of_mem _ h')) hφ
    cases A with
    | nil =>
      cases B with
      | nil => simpa [Prog.resolved, ha] using ih'
      | cons y ys => simpa [Prog.resolved, ha] using ih'
    | cons a' A' => simpa [Prog.resolved, ha] using ih'

theorem head_cons {σ : List BlockId} {b : BlockId} (h : σ.head? = some b) :
    ∃ σ', σ = b :: σ' := by
  cases σ with
  | nil => simp at h
  | cons y σ' => simp at h; subst h; exact ⟨σ', rfl⟩

/-- The block a walk is in decides what a run hands back, so the run that follows the
same blocks hands back the same. -/
theorem returns_append {σ : List BlockId} {b : BlockId} (h : σ.head? = some b)
    (steps : List BlockId) : P.returns (steps ++ σ) = P.returns (steps ++ [b]) := by
  obtain ⟨σ', rfl⟩ := head_cons h
  cases steps <;> simp [Prog.returns]

/-- The value a run holds after the blocks of a walk is the value the walk traced it
to, taken where the walk began.

`steps = A ++ B`, and the induction runs over `B`, the blocks the run entered first. The
φ-nodes the walk resolved are of its blocks, and a block of `B` that defines `x` is the
first one that reads it, so the edge the walk resolved `x` to is the edge the run took. -/
theorem val_resolved {σ : List BlockId} {b : BlockId} (hσ : σ.head? = some b)
    {steps : List BlockId} {u : ValId}
    (huniq : ∀ q q' blk blk' x, P.block? q = some blk → P.block? q' = some blk' →
      x ∈ blk.defs → x ∈ blk'.defs → q = q')
    (hdisj : ∀ q blk φ, P.block? q = some blk → φ ∈ blk.phis → φ.dst ∉ blk.callDsts)
    (hnd : (steps ++ σ).Nodup)
    (hu : ∀ t ∈ steps, ∀ blk, P.block? t = some blk → u ∉ blk.defs) :
    ∀ (B A : List BlockId), steps = A ++ B → ∀ x,
      Resolves (P.resolved (steps ++ [b])) x u →
      P.val (B ++ σ) x ≠ none → P.val (B ++ σ) x = P.val σ u := by
  intro B
  induction B with
  | nil =>
    intro A hA x hx hv
    cases hx with
    | base _ => rfl
    | step hres _ =>
      exfalso
      obtain ⟨t', ht', φ, hφ⟩ := resolved_dst steps hres
      obtain ⟨blk', hb', hd'⟩ := phiOf_defs hφ
      obtain ⟨id, hid⟩ := Option.ne_none_iff_exists'.mp hv
      obtain ⟨q, hq, blk, hb, hd⟩ := val_defined (by simpa using hid)
      have hqt := huniq q t' blk blk' x hb hb' hd hd'
      subst hqt
      exact (List.nodup_append.mp hnd).2.2 q ht' q (by simpa using hq) rfl
  | cons t B' ih =>
    intro A hA x hx hv
    have hts : t ∈ steps := by rw [hA]; simp
    cases hb : P.block? t with
    | none => simp [Prog.val, hb] at hv
    | some blk =>
      by_cases hcall : x ∈ blk.callDsts
      · exfalso
        cases hx with
        | base _ => exact hu t hts blk hb (Block.mem_defs_call hcall)
        | step hres _ =>
          obtain ⟨t', ht', φ, hφ⟩ := resolved_dst steps hres
          obtain ⟨blk', hb', hmem, hdst⟩ := phiOf_mem hφ
          have hq := huniq t' t blk' blk x hb' hb (hdst ▸ Block.mem_defs_phi hmem)
            (Block.mem_defs_call hcall)
          subst hq
          have hbb : blk' = blk := Option.some.inj (hb'.symm.trans hb)
          subst hbb
          exact hdisj t' blk' φ hb' hmem (by rw [hdst]; exact hcall)
      · cases hf : blk.phis.find? (·.dst == x) with
        | none =>
          have hval := val_other (τ := B' ++ σ) hb hcall hf
          change P.val (t :: (B' ++ σ)) x ≠ none at hv
          change P.val (t :: (B' ++ σ)) x = _
          rw [hval] at hv ⊢
          exact ih (A ++ [t]) (by simp [hA]) x hx hv
        | some φ =>
          have hφ : P.phiOf t x = some φ := by simp [Prog.phiOf, hb, hf]
          obtain ⟨σ', rfl⟩ := head_cons hσ
          obtain ⟨τ'', hτ⟩ : ∃ τ'', B' ++ (b :: σ') = B'.headD b :: τ'' := by
            cases B' <;> simp
          have hvx : P.val (t :: (B' ++ (b :: σ'))) x =
              (φ.edge (B'.headD b)).bind (P.val (B' ++ (b :: σ'))) := by
            rw [hτ]; exact val_phi hb hcall hf
          change P.val (t :: (B' ++ (b :: σ'))) x ≠ none at hv
          change P.val (t :: (B' ++ (b :: σ'))) x = _
          rw [hvx] at hv ⊢
          have hnoA : ∀ a ∈ A, P.phiOf a x = none := by
            intro a ha
            cases hpa : P.phiOf a x with
            | none => rfl
            | some φ' =>
              exfalso
              obtain ⟨blka, hba, hda⟩ := phiOf_defs hpa
              have hxt : x ∈ blk.defs := by
                have := Block.mem_defs_phi (List.mem_of_find?_eq_some hf)
                simpa using (by simpa using List.find?_some hf : φ.dst = x) ▸ this
              have := huniq a t blka blk x hba hb hda hxt
              subst this
              rw [hA] at hnd
              have := (List.nodup_append.mp hnd).1
              exact (List.nodup_append.mp this).2.2 a ha a (List.mem_cons_self ..) rfl
          have hres := resolved_at (P := P) (b := b) (B := B') A hnoA hφ
          have hsteps : steps ++ [b] = A ++ t :: (B' ++ [b]) := by simp [hA]
          have hres' : P.resolved (steps ++ [b]) x = φ.edge (B'.headD b) := by
            rw [hsteps]; exact hres
          cases hpe : φ.edge (B'.headD b) with
          | none => rw [hpe] at hv; exact absurd rfl hv
          | some e' =>
            rw [hpe] at hv
            change P.val (B' ++ (b :: σ')) e' ≠ none at hv
            change P.val (B' ++ (b :: σ')) e' = _
            cases hx with
            | base h0 => rw [hres', hpe] at h0; simp at h0
            | step hr hrest =>
              rw [hres', hpe] at hr
              cases hr
              exact ih (A ++ [t]) (by simp [hA]) e' hrest hv

/-! ## A report is a path every run can follow -/

theorem logsFrom_mem {v : ValId} : ∀ (l : List Instr) (k i : Nat),
    (i, v) ∈ logsFrom k l → Instr.log v ∈ l := by
  intro l
  induction l with
  | nil => intro k i h; simp [logsFrom] at h
  | cons ins l ih =>
    intro k i h
    cases ins with
    | call d => simp only [logsFrom] at h; exact List.mem_cons_of_mem _ (ih _ _ h)
    | log a =>
      simp only [logsFrom, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩ | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)

theorem sites_mem {b i v : Nat} (h : (b, i, v) ∈ P.sites) :
    ∃ blk, P.block? b = some blk ∧ Instr.log v ∈ blk.body := by
  unfold Prog.sites at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨b', _, h⟩ := h
  cases hb : P.block? b' with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨⟨i', v'⟩, hm, rfl, rfl, rfl⟩ := h
    exact ⟨blk, hb, logsFrom_mem _ _ _ hm⟩

/-- What a report holds: the call it is about, the walk, and the return it reaches. -/
theorem mem_reports {r : Report} (hr : r ∈ P.reports) :
    (r.site.1, r.site.2, r.logged) ∈ P.sites ∧ r.steps ∈ P.walks r.site.1 P.n [] ∧
    ∃ w, P.returns (r.steps ++ [r.site.1]) = some w ∧
      Resolves (P.resolved (r.steps ++ [r.site.1])) w r.logged := by
  unfold Prog.reports at hr
  rw [List.mem_filterMap] at hr
  obtain ⟨⟨b, i, v⟩, hs, hrep⟩ := hr
  unfold Prog.report at hrep
  obtain ⟨steps, hsteps, hf⟩ := List.exists_of_findSome?_eq_some hrep
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨ch, hch, rfl⟩ := hf
  unfold Prog.hands at hch
  cases hw : P.returns (steps ++ [b]) with
  | none => simp [hw] at hch
  | some w =>
    simp only [hw] at hch
    cases ht : trace (P.resolved (steps ++ [b])) (P.n + 1) w with
    | none => simp [ht] at hch
    | some ch' =>
      simp only [ht] at hch
      by_cases hl : (ch'.getLast? == some v) = true
      · simp only [hl, ite_true, Option.some.injEq] at hch
        subst hch
        refine ⟨hs, hsteps, w, ?_, ?_⟩
        · simp [hw]
        · simp only [beq_iff_eq] at hl
          simpa using trace_resolves _ _ _ _ ht hl
      · simp [hl] at hch

/-- **Soundness of the walk.** A report holds on every run that reaches the log call. The
run follows the walk's blocks, and returns the value that the log call logged.

Everything that makes the report is in the walk: the φ-nodes it resolved are of blocks the
walk entered after the log, and a φ-node of an earlier block stands for itself. So `σ`, the
run before the log, is free. A merge earlier than the log may have taken either edge, and
the report is still right. This is why the walk may not expand such a merge to all of its
edges (`expand_unsound`). -/
theorem sound (hwf : WF P) {r : Report} (hr : r ∈ P.reports) {σ : List BlockId}
    (hσ : Trail P σ) (hb : σ.head? = some r.site.1) :
    Trail P (r.steps ++ σ) ∧ P.Same σ (r.steps ++ σ) r.logged := by
  obtain ⟨hsite, hwalk, w, hret, hres⟩ := mem_reports hr
  have htrail : Trail P (r.steps ++ σ) :=
    walks_trail hb P.n [] (by simpa using hσ) r.steps hwalk
  have hnd : (r.steps ++ σ).Nodup := htrail.nodup fun p t hs => (hwf.forward p t hs).1
  -- the log call reads a value that the run holds
  obtain ⟨blk, hblk, hlog⟩ := sites_mem hsite
  have huse := hwf.usesDefined σ hσ
  obtain ⟨σ', hσ'⟩ := head_cons hb
  have hsome : (P.val σ r.logged).isSome = true := by
    rw [hσ'] at huse ⊢
    unfold Prog.usesAt at huse
    simp only [hblk, Bool.and_eq_true] at huse
    have := (List.all_eq_true.mp huse.1.2) _ hlog
    simpa using this
  obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hsome
  -- the logged value was defined by the run before the log, not by the walk
  have hnot : ∀ t ∈ r.steps, ∀ blk', P.block? t = some blk' → r.logged ∉ blk'.defs := by
    intro t ht blk' hb' hd
    obtain ⟨q, hq, blkq, hbq, hdq⟩ := val_defined hid
    have := hwf.unique t q blk' blkq _ hb' hbq hd hdq
    subst this
    exact (List.nodup_append.mp hnd).2.2 t ht t hq rfl
  -- the return reads a value that the run holds
  have hret' : P.returns (r.steps ++ σ) = some w := by
    rw [returns_append hb]; exact hret
  have hw : (P.val (r.steps ++ σ) w).isSome = true := by
    have huse' := hwf.usesDefined _ htrail
    unfold Prog.returns at hret'
    unfold Prog.usesAt at huse'
    cases hτ : r.steps ++ σ with
    | nil => simp [hτ] at hret'
    | cons q τ =>
      rw [hτ] at hret' huse'
      dsimp only at hret' huse'
      cases hbq : P.block? q with
      | none => simp [hbq] at hret'
      | some blkq =>
        rw [hbq] at hret' huse'
        simp only [Bool.and_eq_true] at huse'
        rcases blkq with ⟨ph, bd, tm⟩
        cases tm with
        | ret a =>
          cases a with
          | none => simp at hret'
          | some a =>
            have : w = a := by simpa using hret'.symm
            subst this
            exact huse'.2
        | jump t => simp at hret'
        | branch y n => simp at hret'
  obtain ⟨id', hid'⟩ := Option.isSome_iff_exists.mp hw
  have key := val_resolved hb hwf.unique hwf.phiNotCall hnd hnot r.steps [] (by simp)
    w hres (by rw [hid']; simp)
  exact ⟨htrail, List.suffix_append _ _, w, id, hret', hid, by rw [key]; exact hid⟩

/-- A report is a run on which one error is logged and then returned. -/
theorem reports_genuine (hwf : WF P) {r : Report} (hr : r ∈ P.reports) :
    ∃ σ τ, Trail P τ ∧ P.Same σ τ r.logged := by
  obtain ⟨hsite, _⟩ := mem_reports hr
  obtain ⟨blk, hblk, _⟩ := sites_mem hsite
  obtain ⟨σ', hσ⟩ := Trail.exists hwf.forward hwf.hasPred r.site.1 (block_lt hblk)
  have := sound hwf hr hσ (by simp)
  exact ⟨_, _, this.1, this.2⟩

end ErrLogReturn
