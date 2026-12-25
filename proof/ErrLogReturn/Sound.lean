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
it is the error the run held at the log. And the walk reads the operand of a φ-node it resolved
as it stood when it entered the block (`Prog.resolved`), as the run does.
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

/-- `x`, read at the trail `τ`, is traced to `u` through the resolved φ-nodes: each resolved one
takes the operand of the edge, read at the trail the rule gives, and `u` is where nothing resolves. -/
inductive Resolves (res : List BlockId → ValId → Option (ValId × List BlockId)) :
    List BlockId → ValId → ValId → Prop where
  | base {τ : List BlockId} {x : ValId} : res τ x = none → Resolves res τ x x
  | step {τ τ' : List BlockId} {x e u : ValId} :
      res τ x = some (e, τ') → Resolves res τ' e u → Resolves res τ x u

private theorem trace_ne_nil {res : List BlockId → ValId → Option (ValId × List BlockId)} :
    ∀ (n : Nat) (τ : List BlockId) (x : ValId) (ch : List ValId),
      trace res n τ x = some ch → ch ≠ [] := by
  intro n
  induction n with
  | zero => intro τ x ch h; simp [trace] at h
  | succ n ih =>
    intro τ x ch h
    unfold trace at h
    cases hr : res τ x with
    | none => simp [hr] at h; subst h; simp
    | some r =>
      obtain ⟨e, τ'⟩ := r
      simp only [hr, Option.map_eq_some_iff] at h
      obtain ⟨ch', _, rfl⟩ := h
      simp

private theorem trace_resolves {res : List BlockId → ValId → Option (ValId × List BlockId)} :
    ∀ (n : Nat) (τ : List BlockId) (x : ValId) (ch : List ValId) (u : ValId),
      trace res n τ x = some ch → ch.getLast? = some u → Resolves res τ x u := by
  intro n
  induction n with
  | zero => intro τ x ch u h; simp [trace] at h
  | succ n ih =>
    intro τ x ch u h hl
    unfold trace at h
    cases hr : res τ x with
    | none =>
      simp only [hr, Option.some.injEq] at h
      subst h
      simp at hl
      subst hl
      exact Resolves.base hr
    | some r =>
      obtain ⟨e, τ'⟩ := r
      simp only [hr, Option.map_eq_some_iff] at h
      obtain ⟨ch', hch', rfl⟩ := h
      cases ch' with
      | nil => exact absurd rfl (trace_ne_nil n τ' e _ hch')
      | cons y ys => exact Resolves.step hr (ih τ' e _ u hch' (by simpa using hl))

/-- A φ-node that the walk resolved is one of a block of the trail. -/
private theorem resolved_dst {x : ValId} {r : ValId × List BlockId} :
    ∀ (τ : List BlockId), P.resolved τ x = some r → ∃ t ∈ τ, ∃ φ, P.phiOf t x = some φ := by
  intro τ
  induction τ with
  | nil => intro h; simp [Prog.resolved] at h
  | cons t τ ih =>
    intro h
    cases τ with
    | nil => simp [Prog.resolved] at h
    | cons p rest =>
      simp only [Prog.resolved] at h
      cases hp : P.phiOf t x with
      | some φ => exact ⟨t, List.mem_cons_self .., φ, hp⟩
      | none =>
        simp only [hp] at h
        obtain ⟨t', ht', hφ⟩ := ih h
        exact ⟨t', List.mem_cons_of_mem _ ht', hφ⟩

theorem head_cons {σ : List BlockId} {b : BlockId} (h : σ.head? = some b) :
    ∃ σ', σ = b :: σ' := by
  cases σ with
  | nil => simp at h
  | cons y σ' => simp at h; subst h; exact ⟨σ', rfl⟩

/-- The block a walk is in decides what a run hands back, so the run that follows the
same blocks hands back the same. -/
private theorem returns_append {σ : List BlockId} {b : BlockId} (h : σ.head? = some b)
    (steps : List BlockId) : P.returns (steps ++ σ) = P.returns (steps ++ [b]) := by
  obtain ⟨σ', rfl⟩ := head_cons h
  cases steps <;> simp [Prog.returns]

/-- The value a run holds after the blocks `B` of a walk is the value the walk traced it to,
taken where the walk began.

The induction runs over `B`, the latest block first. A φ-node of its first block takes the
operand of the edge the run came in on, read before the block, and the walk reads that operand
at the trail before the block too (`Prog.resolved`). So a φ-node that reads a φ-node of a block
the walk entered later, as the φ-nodes of a loop that swap two variables do, is read as the run
reads it. A value that no block of `B` defines is the one the run held at the log, and the
origin `u` is such a value (`hu`). -/
private theorem val_resolved (hwf : WF P) {σ : List BlockId} {b : BlockId} (hσ : σ.head? = some b)
    {u : ValId} :
    ∀ (B : List BlockId), (∀ t ∈ B, ∀ blk, P.block? t = some blk → u ∉ blk.defs) → ∀ x,
      Resolves P.resolved (B ++ [b]) x u →
      P.val (B ++ σ) x ≠ none → P.val (B ++ σ) x = P.val σ u := by
  obtain ⟨σ', rfl⟩ := head_cons hσ
  intro B
  induction B with
  | nil =>
    intro _ x hres _
    cases hres with
    | base _ => rfl
    | step hr _ => simp [Prog.resolved] at hr
  | cons t B' ih =>
    intro hu x hres hv
    have hu' : ∀ q ∈ B', ∀ blk, P.block? q = some blk → u ∉ blk.defs :=
      fun q hq => hu q (List.mem_cons_of_mem _ hq)
    obtain ⟨τ'', hτ⟩ : ∃ τ'', B' ++ (b :: σ') = B'.headD b :: τ'' := by
      cases B' <;> simp
    obtain ⟨r'', hr''⟩ : ∃ r'', B' ++ [b] = B'.headD b :: r'' := by
      cases B' <;> simp
    have htB : (t :: B') ++ [b] = t :: B'.headD b :: r'' := by rw [List.cons_append, hr'']
    cases hb : P.block? t with
    | none => simp [Prog.val, hb] at hv
    | some blk =>
      by_cases hcall : x ∈ blk.callDsts
      · exfalso
        cases hres with
        | base _ => exact hu t (List.mem_cons_self ..) blk hb (Block.mem_defs_call hcall)
        | step hr _ =>
          obtain ⟨t', _, φ, hφ⟩ := resolved_dst _ hr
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
          have hφ : P.phiOf t x = none := by simp [Prog.phiOf, hb, hf]
          change P.val (t :: (B' ++ (b :: σ'))) x ≠ none at hv
          change P.val (t :: (B' ++ (b :: σ'))) x = _
          rw [hval] at hv ⊢
          have hs : P.resolved ((t :: B') ++ [b]) x = P.resolved (B' ++ [b]) x := by
            rw [htB, hr'']; simp [Prog.resolved, hφ]
          refine ih hu' x ?_ hv
          cases hres with
          | base h0 => exact Resolves.base (hs ▸ h0)
          | step h1 h2 => exact Resolves.step (hs ▸ h1) h2
        | some φ =>
          obtain ⟨_, _⟩ := find_phi_dst hf
          have hφ : P.phiOf t x = some φ := by simp [Prog.phiOf, hb, hf]
          have hvx : P.val (t :: (B' ++ (b :: σ'))) x =
              (φ.edge (B'.headD b)).bind (P.val (B' ++ (b :: σ'))) := by
            rw [hτ]; exact val_phi hb hcall hf
          change P.val (t :: (B' ++ (b :: σ'))) x ≠ none at hv
          change P.val (t :: (B' ++ (b :: σ'))) x = _
          rw [hvx] at hv ⊢
          have hs : P.resolved ((t :: B') ++ [b]) x =
              (φ.edge (B'.headD b)).map fun e => (e, B' ++ [b]) := by
            rw [htB, hr'']; simp [Prog.resolved, hφ]
          cases hpe : φ.edge (B'.headD b) with
          | none => rw [hpe] at hv; exact absurd rfl hv
          | some e' =>
            rw [hpe] at hv hs
            change P.val (B' ++ (b :: σ')) e' ≠ none at hv
            change P.val (B' ++ (b :: σ')) e' = _
            cases hres with
            | base h0 => rw [hs] at h0; simp at h0
            | step h1 h2 =>
              rw [hs] at h1
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              exact ih hu' e' h2 hv

/-! ## A report is a path every run can follow -/

private theorem logsFrom_mem {v : ValId} : ∀ (l : List Instr) (k i : Nat),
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

private theorem sites_mem {b i v : Nat} (h : (b, i, v) ∈ P.sites) :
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
private theorem mem_reports {r : Report} (hr : r ∈ P.reports) :
    (r.site.1, r.site.2, r.logged) ∈ P.sites ∧ r.steps ∈ P.walks r.site.1 P.n [] ∧
    ∃ w, P.returns (r.steps ++ [r.site.1]) = some w ∧
      Resolves P.resolved (r.steps ++ [r.site.1]) w r.logged ∧
      P.redefined r.steps r.logged = false := by
  unfold Prog.reports Prog.reportsWith at hr
  rw [List.mem_filterMap] at hr
  obtain ⟨⟨b, i, v⟩, hs, hrep⟩ := hr
  have hs := (List.mem_filter.mp hs).1
  unfold Prog.reportWith Prog.reportIn at hrep
  obtain ⟨steps, hsteps, hf⟩ := List.exists_of_findSome?_eq_some hrep
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨ch, hch, rfl⟩ := hf
  unfold Prog.handsWith at hch
  cases hw : P.returns (steps ++ [b]) with
  | none => simp [hw] at hch
  | some w =>
    simp only [hw] at hch
    cases ht : trace P.resolved (P.n + 1) (steps ++ [b]) w with
    | none => simp [ht] at hch
    | some ch' =>
      simp only [ht] at hch
      by_cases hl : (ch'.getLast? == some v && !(true && P.redefined steps v)) = true
      · simp only [hl, ite_true, Option.some.injEq] at hch
        subst hch
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.true_and] at hl
        refine ⟨hs, hsteps, w, ?_, ?_, hl.2⟩
        · simp
        · simpa using trace_resolves _ _ _ _ _ ht hl.1
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hch
        simp at hch

/-- **Soundness of the walk.** A report holds on every run that reaches the log call. The
run follows the walk's blocks, and returns the value that the log call logged.

Everything that makes the report is in the walk: the φ-nodes it resolved are of blocks the
walk entered after the log, and a φ-node of an earlier block stands for itself. So `σ`, the
run before the log, is free. A merge earlier than the log may have taken either edge, and
the report is still right. This is why the walk may not expand such a merge to all of its
edges. The run may also have been round a loop and entered the walk's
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
  have key := val_resolved hwf hb r.steps hu w hres (hwf.val_ret htrail hret')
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
