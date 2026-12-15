import ErrLogReturn.WfSound

/-!
# Soundness of the walk

A report says: after the log call, this path reaches a return that hands back what was
logged. The path is all the walk knows. It starts from the log call, and the runs that got
there differ in everything before it, such as which edge each earlier merge took, and how
many times each loop went round. `sound` says the report holds for every one of those
runs, not for one.

A run may enter a block of the walk before the log, as a run does that goes round a loop,
so the blocks of the walk are not new to the run. What keeps the report right is the
fresh-value rule: the origin of the returned value is defined by no block of the walk, so
it is the error the run held at the log. And `WF.phiScc` keeps the φ-nodes that the walk
resolved from being read before the walk entered them.
-/

namespace ErrLogReturn

variable {P : Prog}

theorem phiOf_mem {t : BlockId} {x : ValId} {φ : Phi} (h : P.phiOf t x = some φ) :
    ∃ blk, P.block? t = some blk ∧ φ ∈ blk.phis ∧ φ.dst = x := by
  unfold Prog.phiOf at h
  cases hb : P.block? t with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Option.bind_some] at h
    exact ⟨blk, rfl, (find_phi_dst h).1, (find_phi_dst h).2⟩

theorem phiOf_defs {t : BlockId} {x : ValId} {φ : Phi} (h : P.phiOf t x = some φ) :
    ∃ blk, P.block? t = some blk ∧ x ∈ blk.defs := by
  obtain ⟨blk, hb, hm, hd⟩ := phiOf_mem h
  exact ⟨blk, hb, hd ▸ Block.mem_defs_phi hm⟩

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
`x`, from the block that follows it in the walk. -/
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

/-- A run reaches a block of the walk after another of it only along the walk. -/
theorem trail_reach_later {A R : List BlockId} {t : BlockId} (h : Trail P (A ++ t :: R)) :
    ∀ q ∈ A, Reach P none t q := by
  intro q hq
  obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hq
  have hsuf : Trail P (q :: (A2 ++ t :: R)) := by
    have h' : Trail P (A1 ++ (q :: (A2 ++ t :: R))) := by simpa using h
    exact h'.suffix (by simp)
  exact hsuf.mem_reach t (by simp)

/-- An operand read at the end of the block before `t` is defined by no block that the walk
entered at or after `t`: a call it defines again is a new error, which the fresh rule
(`hu`) leaves out, and a φ-node it resolved again would be read as of the later entry,
which `WF.phiScc` rules out. -/
theorem operand_fresh (hwf : WF P) {A B' σ' τ'' : List BlockId} {b t p : BlockId}
    {u : ValId} {blk : Block} {φ : Phi} {e' : ValId}
    (htrail : Trail P (A ++ t :: (B' ++ b :: σ')))
    (hτ : B' ++ (b :: σ') = p :: τ'')
    (hu : ∀ q ∈ A ++ t :: B', ∀ blk, P.block? q = some blk → u ∉ blk.defs)
    (hb : P.block? t = some blk) (hφ : φ ∈ blk.phis) (he : (p, e') ∈ φ.edges)
    (hrest : Resolves (P.resolved ((A ++ t :: B') ++ [b])) e' u) :
    ∀ q ∈ A ++ [t], ∀ blk', P.block? q = some blk' → e' ∉ blk'.defs := by
  intro q hq blk' hb' hd'
  have hqs : q ∈ A ++ t :: B' := by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · simp at hq; simp [hq]
  cases hrest with
  | base _ => exact hu q hqs blk' hb' hd'
  | step hr2 _ =>
    obtain ⟨t', ht', φ', hφ'⟩ := resolved_dst (A ++ t :: B') hr2
    obtain ⟨blk'', hb'', hmem, hdst⟩ := phiOf_mem hφ'
    have hq' := hwf.unique t' q blk'' blk' e' hb'' hb' (hdst ▸ Block.mem_defs_phi hmem) hd'
    subst hq'
    have hbb : blk'' = blk' := Option.some.inj (hb''.symm.trans hb')
    subst hbb
    -- the operand is a φ-node of `q`, which the walk enters at or after `t`
    have hsuf : Trail P (t :: (B' ++ b :: σ')) := htrail.suffix (by simp)
    rw [hτ] at hsuf
    have hedge : t ∈ P.succs p := hsuf.succ
    have htail : Trail P (p :: τ'') := hsuf.tail
    have hts : Reach P none t t' := by
      rcases List.mem_append.mp hq with hq | hq
      · exact trail_reach_later htrail t' hq
      · have : t' = t := by simpa using hq
        subst this; exact Reach.refl (by simp)
    obtain ⟨q'', blk3, hb3, hd3, hdom⟩ := hwf.operandDom t blk φ p e' hb hφ he
    have hq3 := hwf.unique q'' t' blk3 blk'' e' hb3 hb'' hd3 hd'
    subst hq3
    have hqp : Reach P none q'' p := htail.mem_reach q'' (hdom _ htail)
    have hqt : Reach P none q'' t := Reach.step hqp hedge (by simp)
    exact hwf.phiScc t blk φ p e' q'' blk'' φ' hb hφ he hb'' hmem hdst ⟨hqt, hts⟩

/-- The value a run holds after the blocks of a walk is the value the walk traced it
to, taken where the walk began.

`steps = A ++ B`, and the induction runs over `B`, the blocks the run entered first. `A`
is what was peeled: the blocks entered after those of `B`, which define none of the
values read so far. The walk resolved each φ-node by the block it entered, so it holds
for the run when a φ-node of a block of `B` is the first of the blocks that define it.
That is what `WF.phiScc` gives: an operand read at the end of a block is not a φ-node of
a block that the walk enters after it. -/
theorem val_resolved (hwf : WF P) {σ : List BlockId} {b : BlockId} (hσ : σ.head? = some b)
    {steps : List BlockId} {u : ValId} (htrail : Trail P (steps ++ σ))
    (hu : ∀ t ∈ steps, ∀ blk, P.block? t = some blk → u ∉ blk.defs) :
    ∀ (B A : List BlockId), steps = A ++ B → ∀ x,
      (∀ q ∈ A, ∀ blk, P.block? q = some blk → x ∉ blk.defs) →
      Resolves (P.resolved (steps ++ [b])) x u →
      P.val (B ++ σ) x ≠ none → P.val (B ++ σ) x = P.val σ u := by
  intro B
  induction B with
  | nil =>
    intro A hA x hx hres hv
    cases hres with
    | base _ => rfl
    | step hr _ =>
      exfalso
      obtain ⟨t', ht', φ, hφ⟩ := resolved_dst steps hr
      obtain ⟨blk', hb', hd'⟩ := phiOf_defs hφ
      exact hx t' (by simpa [hA] using ht') blk' hb' hd'
  | cons t B' ih =>
    intro A hA x hx hres hv
    have hts : t ∈ steps := by rw [hA]; simp
    have hsteps : steps ++ [b] = A ++ t :: (B' ++ [b]) := by simp [hA]
    obtain ⟨σ', rfl⟩ := head_cons hσ
    cases hb : P.block? t with
    | none => simp [Prog.val, hb] at hv
    | some blk =>
      by_cases hcall : x ∈ blk.callDsts
      · exfalso
        cases hres with
        | base _ => exact hu t hts blk hb (Block.mem_defs_call hcall)
        | step hr _ =>
          obtain ⟨t', ht', φ, hφ⟩ := resolved_dst steps hr
          obtain ⟨blk', hb', hmem, hdst⟩ := phiOf_mem hφ
          have hq := hwf.unique t' t blk' blk x hb' hb (hdst ▸ Block.mem_defs_phi hmem)
            (Block.mem_defs_call hcall)
          subst hq
          have hbb : blk' = blk := Option.some.inj (hb'.symm.trans hb)
          subst hbb
          exact hwf.phiNotCall t' blk' φ hb' hmem (by rw [hdst]; exact hcall)
      · cases hf : blk.phis.find? (·.dst == x) with
        | none =>
          have hval := val_other (τ := B' ++ (b :: σ')) hb hcall hf
          change P.val (t :: (B' ++ (b :: σ'))) x ≠ none at hv
          change P.val (t :: (B' ++ (b :: σ'))) x = _
          rw [hval] at hv ⊢
          refine ih (A ++ [t]) (by simp [hA]) x ?_ hres hv
          intro q hq blk' hb' hd'
          rcases List.mem_append.mp hq with hq | hq
          · exact hx q hq blk' hb' hd'
          · have hqt : q = t := by simpa using hq
            subst hqt
            have hbb : blk' = blk := Option.some.inj (hb'.symm.trans hb)
            subst hbb
            unfold Block.defs at hd'
            rcases List.mem_append.mp hd' with hd' | hd'
            · obtain ⟨φ, hφ, hdd⟩ := List.mem_map.mp hd'
              exact find_phi_none hf φ hφ hdd
            · exact hcall hd'
        | some φ =>
          obtain ⟨hφmem, hφd⟩ := find_phi_dst hf
          have hφ : P.phiOf t x = some φ := by simp [Prog.phiOf, hb, hf]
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
              exact hx a ha blka hba hda
          have hres' : P.resolved (steps ++ [b]) x = φ.edge (B'.headD b) := by
            rw [hsteps]; exact resolved_at (B := B') A hnoA hφ
          cases hpe : φ.edge (B'.headD b) with
          | none => rw [hpe] at hv; exact absurd rfl hv
          | some e' =>
            rw [hpe] at hv
            change P.val (B' ++ (b :: σ')) e' ≠ none at hv
            change P.val (B' ++ (b :: σ')) e' = _
            cases hres with
            | base h0 => rw [hres', hpe] at h0; simp at h0
            | step hr hrest =>
              rw [hres', hpe] at hr
              cases hr
              refine ih (A ++ [t]) (by simp [hA]) e' ?_ hrest hv
              have htr : Trail P (A ++ t :: (B' ++ b :: σ')) := by
                have := htrail
                rw [hA] at this
                simpa using this
              have hu' : ∀ q ∈ A ++ t :: B', ∀ blk, P.block? q = some blk → u ∉ blk.defs := by
                rw [← hA]; exact hu
              have hrest' : Resolves (P.resolved ((A ++ t :: B') ++ [b])) e' u := by
                rw [← hA]; exact hrest
              exact operand_fresh hwf htr hτ hu' hb hφmem (Phi.edge_mem hpe) hrest'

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
    | callSelf a => simp only [logsFrom] at h; exact List.mem_cons_of_mem _ (ih _ _ h)
    | callFn g args dst => simp only [logsFrom] at h; exact List.mem_cons_of_mem _ (ih _ _ h)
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

/-- What a report holds: the call it is about, the walk, and the return it reaches, whose
origin no block of the walk defines again. -/
theorem mem_reports {r : Report} (hr : r ∈ P.reports) :
    (r.site.1, r.site.2, r.logged) ∈ P.sites ∧ r.steps ∈ P.walks r.site.1 P.n [] ∧
    ∃ w, P.returns (r.steps ++ [r.site.1]) = some w ∧
      Resolves (P.resolved (r.steps ++ [r.site.1])) w r.logged ∧
      P.redefined r.steps r.logged = false := by
  unfold Prog.reports Prog.reportsWith at hr
  rw [List.mem_filterMap] at hr
  obtain ⟨⟨b, i, v⟩, hs, hrep⟩ := hr
  unfold Prog.reportWith Prog.reportIn at hrep
  obtain ⟨steps, hsteps, hf⟩ := List.exists_of_findSome?_eq_some hrep
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨ch, hch, rfl⟩ := hf
  unfold Prog.handsWith at hch
  cases hw : P.returns (steps ++ [b]) with
  | none => simp [hw] at hch
  | some w =>
    simp only [hw] at hch
    cases ht : trace (P.resolved (steps ++ [b])) (P.n + 1) w with
    | none => simp [ht] at hch
    | some ch' =>
      simp only [ht] at hch
      by_cases hl : (ch'.getLast? == some v && !(true && P.redefined steps v)) = true
      · simp only [hl, ite_true, Option.some.injEq] at hch
        subst hch
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.true_and] at hl
        refine ⟨hs, hsteps, w, ?_, ?_, hl.2⟩
        · simp
        · simpa using trace_resolves _ _ _ _ ht hl.1
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hch
        simp at hch

/-- **Soundness of the walk.** A report holds on every run that reaches the log call. The
run follows the walk's blocks, and returns the value that the log call logged.

Everything that makes the report is in the walk: the φ-nodes it resolved are of blocks the
walk entered after the log, and a φ-node of an earlier block stands for itself. So `σ`, the
run before the log, is free. A merge earlier than the log may have taken either edge, and
the report is still right. This is why the walk may not expand such a merge to all of its
edges (`expand_unsound`). The run may also have been round a loop and entered the walk's
blocks before: a value that the walk defines again is a new error, so the report stands
only for the one the log call held. The walk leaves out the loop exits of `Prog.exits`, and
that costs the proof nothing: it still follows edges, so every run it makes is a run
(`walks_trail`). -/
theorem sound (hwf : WF P) {r : Report} (hr : r ∈ P.reports) {σ : List BlockId}
    (hσ : Trail P σ) (hb : σ.head? = some r.site.1) :
    Trail P (r.steps ++ σ) ∧ P.Same σ (r.steps ++ σ) r.logged := by
  obtain ⟨hsite, hwalk, w, hret, hres, hred⟩ := mem_reports hr
  have htrail : Trail P (r.steps ++ σ) :=
    walks_trail (P.exits r.site.1) hb P.n [] (by simpa using hσ) r.steps hwalk
  obtain ⟨blk, hblk, hlog⟩ := sites_mem hsite
  obtain ⟨id, hid⟩ := Option.ne_none_iff_exists'.mp (hwf.val_log hσ hb hblk hlog)
  -- the walk defines no block that holds what was logged
  have hu : ∀ t ∈ r.steps, ∀ blk', P.block? t = some blk' → r.logged ∉ blk'.defs := by
    intro t ht blk' hb' hd
    unfold Prog.redefined at hred
    have := List.any_eq_false.mp hred t ht
    rw [hb'] at this
    simp [hd] at this
  have hret' : P.returns (r.steps ++ σ) = some w := by
    rw [returns_append hb]; exact hret
  have key := val_resolved hwf hb htrail hu r.steps [] (by simp) w (by simp) hres
    (hwf.val_ret htrail hret')
  exact ⟨htrail, List.suffix_append _ _, w, id, hret', hid, by rw [key]; exact hid⟩

/-- A report is a run on which one error is logged and then returned. -/
theorem reports_genuine (hwf : WF P) {r : Report} (hr : r ∈ P.reports) :
    ∃ σ τ, Trail P τ ∧ P.Same σ τ r.logged := by
  obtain ⟨hsite, _⟩ := mem_reports hr
  obtain ⟨blk, hblk, _⟩ := sites_mem hsite
  obtain ⟨σ', hσ⟩ := hwf.reachable r.site.1 (block_lt hblk)
  have := sound hwf hr hσ (by simp)
  exact ⟨_, _, this.1, this.2⟩

end ErrLogReturn
