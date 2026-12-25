import ErrLogReturn.Sound

/-!
# What a helper logs: the parts of the rule

`summaryLogs` (`internal/summary.go`) says that input `p` of a function is logged when
every path that returns logs it. It is a forward must-analysis over the blocks: the set a
block starts with is the intersection over its predecessors, and a log call adds the inputs
that its argument carries on every edge of a merge (`walkerMustInputs`). An edge on which the
input is known to be nil counts as having logged it, since a nil error is not a failure to
log (`summaryNilEdge`).

This file has the parts of that rule and what they mean on a run: what a value carries
(`carries`, `carries_val`), the nil edge (`nilEdge`), and a block on every path (`allPaths`).
`Sys.lean` puts them together for functions that call each other, and proves the rule there
(`Sys.logs_sound`).

An input of the model is a call in the entry block: the error the caller handed in.

On a graph with no cycle the greatest fixpoint that the analyzer iterates to is what the
recursion over the blocks computes, so the functions here recurse. A graph with a cycle is
outside this file: its theorems assume `Forward`, that every edge goes to a later block, and
the loops of the model are not in the summary yet.
-/

namespace ErrLogReturn

variable {P : Prog}

/-- Every edge goes to a later block: the programs with no cycle, which this file covers. -/
def Prog.Forward (P : Prog) : Prop := ∀ p t, t ∈ P.succs p → p < t ∧ t < P.n

/-- `Forward`, decided. -/
def Prog.forwardB (P : Prog) : Bool :=
  (List.range P.n).all fun p => (P.succs p).all fun t => decide (p < t) && decide (t < P.n)

theorem Prog.forwardB_sound (h : P.forwardB = true) : P.Forward := by
  intro p t ht
  by_cases hp : p < P.n
  · have := (List.all_eq_true.mp h) p (List.mem_range.mpr hp)
    have := (List.all_eq_true.mp this) t ht
    simpa using this
  · rw [succs_of_not_lt hp] at ht; simp at ht

/-- `x` carries `p` when it is `p`, or a φ-node and every edge of it carries `p`
(`walker.meet`: a merge carries what all of its edges carry). -/
def Prog.carries (P : Prog) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      match P.phiAny x with
      | some φ => !φ.edges.isEmpty && φ.edges.all fun e => P.carries p n e.2
      | none => false

/-- The rejected rule for a merge: it carries `p` when any edge carries it. -/
def Prog.mayCarries (P : Prog) (p : ValId) : Nat → ValId → Bool
  | 0, _ => false
  | n + 1, x =>
    x == p ||
      match P.phiAny x with
      | some φ => φ.edges.any fun e => P.mayCarries p n e.2
      | none => false

/-- The edge from `q` to `t` is the nil edge of input `p`: `q` branches on `p == nil` (or
`p != nil`), and `t` is the side where `p` is nil (`summaryNilEdge`). -/
def Prog.nilEdge (P : Prog) (p : ValId) (q t : BlockId) : Bool :=
  match P.block? q with
  | some { term := .branch y n, cond := .nilTest x yesIsNil, .. } =>
    x == p && t == (if yesIsNil then y else n)
  | _ => false

/-- The rejected rule for the nil edge: the side where `p` is not nil. -/
def Prog.nonNilEdge (P : Prog) (p : ValId) (q t : BlockId) : Bool :=
  match P.block? q with
  | some { term := .branch y n, cond := .nilTest x yesIsNil, .. } =>
    x == p && t == (if yesIsNil then n else y)
  | _ => false

/-- `gen` holds in a block on every path to `b`: the blocks before it all have it, or the edge
into `b` is a nil edge (`nil`), or `b` itself has it. The entry has nothing before it
(`summaryLogs`, the loop over `fn.Blocks`). -/
def Prog.allPaths (P : Prog) (nil : BlockId → BlockId → Bool) (gen : BlockId → Bool) :
    Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (!(P.preds b).isEmpty && (P.preds b).all fun q => nil q b || P.allPaths nil gen f q)

/-- `gen` holds in a block on some path to `b`: the rejected may rule. -/
def Prog.somePath (P : Prog) (gen : BlockId → Bool) : Nat → BlockId → Bool
  | 0, _ => false
  | f + 1, b => gen b || (P.preds b).any fun q => P.somePath gen f q

def Prog.returnBlocks (P : Prog) : List BlockId :=
  (List.range P.n).filter fun b =>
    match P.block? b with
    | some { term := .ret _, .. } => true
    | _ => false

/-! ## What a run logged -/

/-- The input `p`: a call of the entry block. -/
def Prog.IsInput (P : Prog) (p : ValId) : Prop :=
  ∃ blk, P.block? 0 = some blk ∧ p ∈ blk.callDsts

/-- The run `τ` logged `p`: at some block that it entered, a log call read the error
that `p` is. `ρ` is the run at the moment it entered that block. -/
def Prog.Logged (P : Prog) (τ : List BlockId) (p : ValId) : Prop :=
  ∃ ρ q blk a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧
    Instr.log a ∈ blk.body ∧ P.val ρ a = some (p, 0)

/-- The input `p` is not nil on the run `τ`: no step of it takes the nil edge of `p`. A
branch on whether `p` is nil goes to the nil side only for a nil `p`, so a run that the caller
made with a real error never takes it. -/
def Prog.AvoidsNil (P : Prog) (p : ValId) : List BlockId → Prop
  | t :: q :: τ => P.nilEdge p q t = false ∧ P.AvoidsNil p (q :: τ)
  | _ => True

/-- An input is itself on every run. -/
private theorem val_input (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p)
    {τ : List BlockId} (hτ : Trail P τ) : P.val τ p = some (p, 0) := by
  induction hτ with
  | entry => obtain ⟨blk, hb, hc⟩ := hp; exact val_call hb hc
  | @step q t τ h hs ih =>
    obtain ⟨hlt, htn⟩ := hfw q t hs
    obtain ⟨blk, hb⟩ := block_of_lt htn
    obtain ⟨blk0, hb0, hc0⟩ := hp
    have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le q) hlt)
    have hnd : p ∉ blk.defs := fun hd => hne (hwf.unique t 0 blk blk0 p hb hb0 hd
      (Block.mem_defs_call hc0))
    have hcall : p ∉ blk.callDsts := fun hc => hnd (Block.mem_defs_call hc)
    have hf : blk.phis.find? (·.dst == p) = none := by
      cases hf : blk.phis.find? (·.dst == p) with
      | none => rfl
      | some φ =>
        exfalso
        apply hnd
        have := Block.mem_defs_phi (List.mem_of_find?_eq_some hf)
        simpa using (by simpa using List.find?_some hf : φ.dst = p) ▸ this
    rw [val_other hb hcall hf]
    exact ih

private theorem phiAny_phiOf {x : ValId} {φ : Phi} (h : P.phiAny x = some φ) :
    ∃ t, P.phiOf t x = some φ := by
  unfold Prog.phiAny at h
  obtain ⟨blk, hm, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨t, by simp [Prog.phiOf, Prog.block?, ht, hf]⟩

/-- A value that carries the input is the input, wherever it has a value. -/
theorem carries_val (hwf : WF P) (hfw : P.Forward) {p : ValId} (hp : P.IsInput p) :
    ∀ (n : Nat) (x : ValId), P.carries p n x = true → ∀ τ, Trail P τ →
      P.val τ x ≠ none → P.val τ x = some (p, 0) := by
  intro n
  induction n with
  | zero => intro x h; simp [Prog.carries] at h
  | succ n ih =>
    intro x h
    simp only [Prog.carries, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · intro τ hτ _; exact val_input hwf hfw hp hτ
    · cases hφ : P.phiAny x with
      | none => simp [hφ] at h
      | some φ =>
        have hall : ∀ e ∈ φ.edges, P.carries p n e.2 = true := by
          simp only [hφ, Bool.and_eq_true, List.all_eq_true] at h
          exact h.2
        obtain ⟨t, ht⟩ := phiAny_phiOf hφ
        obtain ⟨blkt, hbt, hmt, hdt⟩ := phiOf_mem ht
        intro τ
        induction τ with
        | nil => intro _ hv; exact absurd (by simp [Prog.val]) hv
        | cons q τ' ih2 =>
          intro hτ hv
          obtain ⟨blk, hb⟩ : ∃ blk, P.block? q = some blk := by
            cases hb : P.block? q with
            | none => simp [Prog.val, hb] at hv
            | some blk => exact ⟨blk, rfl⟩
          have hqt : q = t → blk = blkt := fun hq => by
            subst hq; exact Option.some.inj (hb.symm.trans hbt)
          by_cases hc : x ∈ blk.callDsts
          · exfalso
            have hq := hwf.unique q t blk blkt x hb hbt (Block.mem_defs_call hc)
              (hdt ▸ Block.mem_defs_phi hmt)
            have := hqt hq
            subst this
            exact hwf.phiNotCall q blk φ hb hmt (hdt ▸ hc)
          · cases hf : blk.phis.find? (·.dst == x) with
            | none =>
              rw [val_other hb hc hf] at hv ⊢
              cases τ' with
              | nil => exact absurd (by simp [Prog.val]) hv
              | cons p' rest => exact ih2 hτ.tail hv
            | some φ' =>
              have hdx : φ'.dst = x := by simpa using List.find?_some hf
              have hq := hwf.unique q t blk blkt x hb hbt
                (hdx ▸ Block.mem_defs_phi (List.mem_of_find?_eq_some hf))
                (hdt ▸ Block.mem_defs_phi hmt)
              have hφ' : φ' = φ := by
                have h1 : P.phiOf q x = some φ' := by simp [Prog.phiOf, hb, hf]
                rw [hq] at h1
                rw [h1] at ht
                exact Option.some.inj ht
              subst hφ'
              cases τ' with
              | nil => exact absurd (by simp [Prog.val, hb, hc, hf]) hv
              | cons p' rest =>
                rw [val_phi hb hc hf] at hv ⊢
                cases he : φ'.edge p' with
                | none => rw [he] at hv; exact absurd rfl hv
                | some e =>
                  rw [he] at hv
                  have hmem : e ∈ φ'.edges.map (·.2) := by
                    unfold Phi.edge at he
                    cases hfe : φ'.edges.find? (·.1 == p') with
                    | none => simp [hfe] at he
                    | some pr =>
                      simp only [hfe, Option.map_some, Option.some.injEq] at he
                      exact List.mem_map.mpr ⟨pr, List.mem_of_find?_eq_some hfe, he⟩
                  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hmem
                  exact ih pr.2 (hall pr hpr) (p' :: rest) hτ.tail hv

/-- A run that returned: it ends in a block that returns. -/
def Prog.Returned (P : Prog) (τ : List BlockId) : Prop :=
  ∃ r blk x, τ.head? = some r ∧ P.block? r = some blk ∧ blk.term = .ret x

end ErrLogReturn
