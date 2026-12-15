import ErrLogReturn.Sys

/-!
# What a call returns, and the `flows` of a summary

`Prog.val` reads the result of a call as a fresh error, as it reads every call. A call of a
function of the system may instead return an input that it was handed, which is the argument of the
caller at that place. That is what `flows` is about, so this file gives a call result its meaning:

* `Prog.ValR` is the error a value holds on a run, when `res` says, for each call result, which
  input the callee returned (`none`: an error that is none of them). A choice is legal when the
  callee has a run that returns that input (`rf`).
* `Sys.RealFlowD` is a flow that some run has, by call depth, as `LogsDeep` is for `logs`: input `k`
  of `g` flows when some run of `g` returns it, with the calls at a lower depth.
* `Sys.flows_sound`: a table that the rule keeps (closed under `Sys.G`) holds every real flow.
  `flowsAll` is such a table where `flowsFixB` says so, which the differential test checks.
  `flowsAll` is the table the analyzer stores: `summaryFlows` repeats the rule over the functions
  that read one another's `flows` until it stops changing, from a table where nothing flows, and
  so reaches the same least table that the rule keeps.

Two worlds state rules that are not that one:

* `inPlace_miss` (#65): the rule that fills `flows` while a call back into the same function reads
  it, which the analyzer had, stores a table that need not be closed, and misses a flow.
* `pick_unsound` (#62): the rule for `logs` that reads a logged call result through `flows`, a
  may-flow inside a must rule, which the analyzer had (`mayResultLogs`), says a helper logs an
  input that a run does not log. The analyzer reads it through `mustFlowsAll`, the inputs the
  callee returns on every return that is not nil, and says the helper logs neither.
* `opaqueNilWrap_logs` (#62): the rule for `mustFlows` that let a return of nil off only on the nil
  edge of the input (`summaryNilEdge`), which the analyzer had, says a wrapper whose nil test the
  rule cannot read, such as `errors.Is(err, nil)`, carries nothing. The analyzer reads a return of
  nil as asking nothing (`Sys.GMust_iff`), wherever it is.

Four worlds show what that reading keeps: `wrap_logs` (a wrapper returns its input), `nilWrap_logs`
and `opaqueNilWrap_logs` (a wrapper returns nil for nil, and that return does not count against it)
and `deepWrap_logs` (a wrapper that calls itself, which the greatest table keeps). In each the run
logs the input
(`LoggedR`), and `carriesSoundB` fails, since `Prog.Logged` reads a call result as a fresh error:
`logs_sound` is stated over `Prog.Logged`, and a statement over `LoggedR`, which would drop that
hypothesis, is not proved here.

As in `Sys.lean`, the functions have no cycle in their own blocks. A call result is one error per
run (`res` names it by value), which holds since no block runs twice.
-/

namespace ErrLogReturn

variable {P : Prog}

/-- The error that `x` holds on the run `τ`, when the call results are as `res` says: a call
result that `res` maps to input `k` is the argument `k` of its call, read at the same point, and
`rf h k` says that a run of the callee `h` returns its input `k`. Every other value reads as in
`Prog.val`. -/
inductive Prog.ValR (P : Prog) (rf : Nat → Nat → Prop) (res : ValId → Option Nat) :
    List BlockId → ValId → Ident → Prop where
  /-- A call that returned an error no argument is: a fresh one. -/
  | fresh {q : BlockId} {τ : List BlockId} {blk : Block} {x : ValId} :
      P.block? q = some blk → x ∈ blk.callDsts → res x = none → P.ValR rf res (q :: τ) x (x, τ.length)
  /-- A call `x := h(args)` whose callee returned its input `k`. -/
  | result {q : BlockId} {τ : List BlockId} {blk : Block} {h : Nat} {args : List ValId}
      {x : ValId} {k : Nat} {a : ValId} {id : Ident} :
      P.block? q = some blk → Instr.callFn h args (some x) ∈ blk.body → res x = some k → rf h k →
      args[k]? = some a → P.ValR rf res (q :: τ) a id → P.ValR rf res (q :: τ) x id
  /-- A φ-node: the operand of the edge the run came in on. -/
  | phi {q p : BlockId} {τ : List BlockId} {blk : Block} {x e : ValId} {φ : Phi} {id : Ident} :
      P.block? q = some blk → x ∉ blk.callDsts → blk.phis.find? (·.dst == x) = some φ →
      φ.edge p = some e → P.ValR rf res (p :: τ) e id → P.ValR rf res (q :: p :: τ) x id
  /-- A value that the block does not define: what it held before. -/
  | skip {q : BlockId} {τ : List BlockId} {blk : Block} {x : ValId} {id : Ident} :
      P.block? q = some blk → x ∉ blk.callDsts → blk.phis.find? (·.dst == x) = none →
      P.ValR rf res τ x id → P.ValR rf res (q :: τ) x id

/-- Input `k` of `g` flows to its result, when the calls of a run flow as `rf` says: some run
returns it, for some choice of what each call returned. -/
def Sys.RealFlowBy (S : Sys) (rf : Nat → Nat → Prop) (g k : Nat) : Prop :=
  ∃ fn p τ w res, S[g]? = some fn ∧ fn.inputs[k]? = some p ∧ Trail fn.prog τ ∧
    fn.prog.returns τ = some w ∧ fn.prog.ValR rf res τ w (p, 0)

/-- Input `k` of `g` flows to its result on a run whose calls nest at most `d` deep. At depth 0 a
call returns no input. -/
def Sys.RealFlowD (S : Sys) : Nat → Nat → Nat → Prop
  | 0, g, k => S.RealFlowBy (fun _ _ => False) g k
  | d + 1, g, k => S.RealFlowBy (S.RealFlowD d) g k

/-- A value that a run says holds the input `p` is one the rule says may: with as much fuel as
its place in `allDefs`, since each step goes to an earlier definition. -/
theorem flowsFrom_of_valR (hord : P.DefOrder) {t : Nat → Nat → Bool} {rf : Nat → Nat → Prop}
    (hrf : ∀ h k, rf h k → t h k = true) {res : ValId → Option Nat} {p : ValId} :
    ∀ {τ : List BlockId} {x : ValId} {id : Ident}, P.ValR rf res τ x id → id = (p, 0) →
      ∀ n, P.allDefs.idxOf x < n → P.flowsFrom t p n x = true := by
  intro τ x id hv
  induction hv with
  | @fresh q τ blk x hb hc hres =>
    intro hid n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [Prod.mk.injEq] at hid
      simp [Prog.flowsFrom, hid.1]
  | @result q τ blk h args x k a id hb hi hres hk ha _ ih =>
    intro hid n hn
    cases n with
    | zero => omega
    | succ n =>
      have hblk : blk ∈ P.blocks := by
        unfold Prog.block? at hb
        exact List.mem_of_getElem? hb
      have hlt := hord.2 blk hblk h args x hi a (List.mem_of_getElem? ha)
      have hf := ih hid n (by omega)
      simp only [Prog.flowsFrom, Bool.or_eq_true]
      right
      unfold Prog.resultAny
      simp only [List.any_eq_true]
      refine ⟨blk, hblk, _, hi, ?_⟩
      simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      refine ⟨k, (List.getElem?_eq_some_iff.mp ha).1, hrf h k hk, ?_⟩
      simp [argCarries, ha, hf]
  | @phi q p' τ blk x e φ id hb hc hf he _ ih =>
    intro hid n hn
    cases n with
    | zero => omega
    | succ n =>
      have hblk : blk ∈ P.blocks := by
        unfold Prog.block? at hb
        exact List.mem_of_getElem? hb
      obtain ⟨hφ, hd⟩ := find_phi_dst hf
      have hem := Phi.edge_mem he
      have hlt := hord.1 blk hblk φ hφ (p', e) hem
      rw [hd] at hlt
      have hfe := ih hid n (by simp only at hlt; omega)
      simp only [Prog.flowsFrom, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      exact Or.inl (Or.inr ⟨blk, hblk, φ, hφ, by simp [hd], (p', e), hem, hfe⟩)
  | skip hb hc hf _ ih => exact ih

/-- **A table that the rule keeps holds every real flow.** When every flow that the rule finds
from `t` is in `t`, each input that some run of its function returns, at any call depth, is in
`t`. -/
theorem Sys.flows_sound (S : Sys) (hord : ∀ (g : Nat) (fn : Fn), S[g]? = some fn → fn.prog.DefOrder)
    (t : Nat → Nat → Bool) (hclosed : ∀ g j, S.G t g j = true → t g j = true) :
    ∀ d g k, S.RealFlowD d g k → t g k = true := by
  have step : ∀ (rf : Nat → Nat → Prop), (∀ h k, rf h k → t h k = true) →
      ∀ g k, S.RealFlowBy rf g k → t g k = true := by
    intro rf hrf g k ⟨fn, p, τ, w, res, hg, hk, _, hret, hv⟩
    apply hclosed
    have hf := flowsFrom_of_valR (hord g fn hg) hrf hv rfl (fn.prog.allDefs.length + 1)
      (Nat.lt_succ_of_le List.idxOf_le_length)
    unfold Sys.G Sys.byInput
    rw [hg]
    simp only [hk]
    unfold Prog.retAny
    rw [List.any_eq_true]
    cases τ with
    | nil => simp [Prog.returns] at hret
    | cons r τ' =>
      have hr1 : fn.prog.returns [r] = some w := by
        unfold Prog.returns at hret ⊢; exact hret
      refine ⟨r, ?_, by simp [hr1, hf]⟩
      simp only [Prog.returnBlocks, List.mem_filter, List.mem_range]
      cases hb : fn.prog.block? r with
      | none => simp [Prog.returns, hb] at hr1
      | some blk =>
        refine ⟨block_lt hb, ?_⟩
        simp only [Prog.returns, hb] at hr1
        rcases blk with ⟨ph, bd, tm, cd, cs⟩
        cases tm with
        | ret a => rfl
        | jump _ => simp at hr1
        | branch _ _ => simp at hr1
  intro d
  induction d with
  | zero => exact step _ (fun _ _ h => h.elim)
  | succ d ih => exact step _ ih

theorem Sys.flowsAll_closed (S : Sys) (hfix : S.flowsFixB = true) :
    ∀ g j, S.G S.flowsAll g j = true → S.flowsAll g j = true := by
  intro g j h
  have hv : ∃ fn p, S[g]? = some fn ∧ fn.inputs[j]? = some p := by
    unfold Sys.G Sys.byInput at h
    cases hg : S[g]? with
    | none => simp [hg] at h
    | some fn =>
      cases hj : fn.inputs[j]? with
      | none => simp [hg, hj] at h
      | some p => exact ⟨fn, p, rfl, hj⟩
  obtain ⟨fn, p, hg, hj⟩ := hv
  have hgn : g < S.length := (List.getElem?_eq_some_iff.mp hg).1
  have hjn : j < fn.inputs.length := (List.getElem?_eq_some_iff.mp hj).1
  have := List.all_eq_true.mp (List.all_eq_true.mp hfix g (List.mem_range.mpr hgn)) j
    (List.mem_range.mpr (by simpa [hg] using hjn))
  simpa [h] using this

/-- **The `flows` of the model is sound** where it is closed, which `flowsFixB` checks. -/
theorem Sys.flowsAll_sound (S : Sys) (hwf : S.WF) (hfix : S.flowsFixB = true) :
    ∀ d g k, S.RealFlowD d g k → S.flowsAll g k = true :=
  S.flows_sound hwf.order S.flowsAll (S.flowsAll_closed hfix)

/-! ## The table filled in place (#65)

`checker.summary` once stored the entry of a function before it filled it in, and filled `flows`
one return at a time, in block order, with `s.flows[i] |= ...`, once. A return that calls back
into the function read the entry as it stood. `flowsInPlace` is that rule, for a function whose
only calls of the system are calls of itself, reading the other functions from `t`. The analyzer
now repeats the returns until the table stops changing (`summaryFlows`), which stores `flowsAll`. -/

/-- The in-place rule for `flows` of `g`: each return in block order adds what it may hand back,
with a call of `g` itself read from the row as it stands. -/
def Sys.flowsInPlace (S : Sys) (t : Nat → Nat → Bool) (g : Nat) : List Bool :=
  match S[g]? with
  | none => []
  | some fn =>
    fn.prog.returnBlocks.foldl (fun row r =>
      match fn.prog.returns [r] with
      | none => row
      | some w =>
        let v := fun h k => if h == g then row.getD k false else t h k
        (List.range fn.inputs.length).map fun j =>
          row.getD j false ||
            (fn.inputs[j]?).any fun p => fn.prog.flowsFrom v p (fn.prog.allDefs.length + 1) w)
      (fn.inputs.map fun _ => false)

/-- The helper of #65, with the call of itself first in block order:

    func f(a, b error) error {
        if c() { return f(b, a) }
        return b
    } -/
def inPlaceF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1, .call 2], term := .branch 1 2 },
    { phis := [], body := [.callFn 0 [2, 1] (some 3)], term := .ret (some 3) },
    { phis := [], body := [], term := .ret (some 2) } ] }
  inputs := [1, 2]
  asks := [0]

/-- The same helper with its returns in the other order:

    func g(a, b error) error {
        if c() { return b }
        return g(b, a)
    } -/
def inPlaceLateF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1, .call 2], term := .branch 1 2 },
    { phis := [], body := [], term := .ret (some 2) },
    { phis := [], body := [.callFn 0 [2, 1] (some 3)], term := .ret (some 3) } ] }
  inputs := [1, 2]
  asks := [0]

def inPlaceWorld : Sys := [inPlaceF]

def inPlaceLateWorld : Sys := [inPlaceLateF]

theorem inPlaceWorld_wf : inPlaceWorld.wfB = true := by decide

theorem inPlaceLateWorld_wf : inPlaceLateWorld.wfB = true := by decide

/-- The run of `f` that returns `b`, with no call. -/
theorem inPlace_flows_b : inPlaceWorld.RealFlowD 0 0 1 :=
  ⟨inPlaceF, 2, [2, 0], 2, fun _ => none, rfl, rfl, Trail.step Trail.entry (by decide), rfl,
    .skip (blk := { phis := [], body := [], term := .ret (some 2) }) rfl (by decide) rfl
      (.fresh (blk := { phis := [], body := [.call 1, .call 2], term := .branch 1 2 }) rfl
        (by decide) rfl)⟩

/-- The run of `f` that calls itself, where the call returns its input `b`, which is `a`. -/
theorem inPlace_flows_a : inPlaceWorld.RealFlowD 1 0 0 := by
  refine ⟨inPlaceF, 1, [1, 0], 3, fun x => if x == 3 then some 1 else none, rfl, rfl,
    Trail.step Trail.entry (by decide), rfl, ?_⟩
  refine .result (blk := { phis := [], body := [.callFn 0 [2, 1] (some 3)], term := .ret (some 3) })
    (h := 0) (args := [2, 1]) (k := 1) (a := 1) rfl (by simp) rfl inPlace_flows_b rfl ?_
  exact .skip (blk := { phis := [], body := [.callFn 0 [2, 1] (some 3)], term := .ret (some 3) })
    rfl (by decide) rfl
    (.fresh (blk := { phis := [], body := [.call 1, .call 2], term := .branch 1 2 }) rfl
      (by decide) rfl)

/-- **Filling `flows` in place misses a flow of a call back into the function (#65).** Both inputs
of `f` flow to its result, on runs of depth 0 and 1. The in-place rule says only `b` does: the
return that calls `f` comes first, and reads an entry that is still empty. That table is not one
the rule keeps, so `flows_sound` does not apply to it, and the flow it leaves out is real. With the
returns in the other order, it has both, so what it misses depends on block order. The table that
the analyzer stores, `flowsAll`, is closed (`flowsFixB`), so `flowsAll_sound` applies to it, and it
has both flows in either order: a caller that logs the result of `f(x, y)` and returns `x` is
reported. -/
theorem inPlace_miss :
    inPlaceWorld.wfB = true ∧ inPlaceWorld.RealFlowD 1 0 0 ∧ inPlaceWorld.RealFlowD 0 0 1 ∧
    inPlaceWorld.flowsInPlace (fun _ _ => false) 0 = [false, true] ∧
    inPlaceWorld.G (Table.get [[false, true]]) 0 0 = true ∧
    inPlaceLateWorld.flowsInPlace (fun _ _ => false) 0 = [true, true] ∧
    inPlaceWorld.flowsFixB = true ∧
    inPlaceWorld.flowsAll 0 0 = true ∧ inPlaceWorld.flowsAll 0 1 = true ∧
    inPlaceLateWorld.flowsFixB = true ∧
    inPlaceLateWorld.flowsAll 0 0 = true ∧ inPlaceLateWorld.flowsAll 0 1 = true := by
  refine ⟨inPlaceWorld_wf, inPlace_flows_a, inPlace_flows_b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- **The table the analyzer stores holds both flows of `f` (#65).** `flowsAll_sound` applied to
`f`: every input that a run of `f` returns, at any call depth, is in `flowsAll`. -/
theorem inPlace_stored_sound : ∀ d k, inPlaceWorld.RealFlowD d 0 k → inPlaceWorld.flowsAll 0 k = true :=
  fun d => inPlaceWorld.flowsAll_sound (Sys.wfB_sound inPlaceWorld_wf) (by decide) d 0

/-! ## A logged call result (#62) -/

/-- The run `τ` logged `p`, when the call results are as `res` says. -/
def Prog.LoggedR (P : Prog) (rf : Nat → Nat → Prop) (res : ValId → Option Nat)
    (τ : List BlockId) (p : ValId) : Prop :=
  ∃ ρ q blk a, ρ <:+ τ ∧ ρ.head? = some q ∧ P.block? q = some blk ∧
    Instr.log a ∈ blk.body ∧ P.ValR rf res ρ a (p, 0)

/-- `func pick(a, b error) error { if c() { return a }; return b }` -/
def pickF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1, .call 2], term := .branch 1 2 },
    { phis := [], body := [], term := .ret (some 1) },
    { phis := [], body := [], term := .ret (some 2) } ] }
  inputs := [1, 2]
  asks := []

/-- `func logPick(a, b error) { sink(pick(a, b)) }` -/
def logPickF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1, .call 2, .callFn 0 [1, 2] (some 3), .log 3], term := .ret none } ] }
  inputs := [1, 2]
  asks := [0]

def pickWorld : Sys := [pickF, logPickF]

theorem pickWorld_wf : pickWorld.wfB = true := by decide

/-- What `pick` returned, on the run of `logPick` below: its input `a`. -/
def pickRes (x : ValId) : Option Nat := if x == 3 then some 0 else none

/-- The run of `pick` that returns `a`. -/
theorem pick_flows_a : pickWorld.RealFlowD 0 0 0 :=
  ⟨pickF, 1, [1, 0], 1, fun _ => none, rfl, rfl, Trail.step Trail.entry (by decide), rfl,
    .skip (blk := { phis := [], body := [], term := .ret (some 1) }) rfl (by decide) rfl
      (.fresh (blk := { phis := [], body := [.call 1, .call 2], term := .branch 1 2 }) rfl
        (by decide) rfl)⟩

def logPickBlock : Block :=
  { phis := [], body := [.call 1, .call 2, .callFn 0 [1, 2] (some 3), .log 3], term := .ret none }

/-- On that run the value `logPick` logs is `a`, and never `b`. -/
theorem logPick_value {id : Ident}
    (h : logPickF.prog.ValR (pickWorld.RealFlowD 0) pickRes [0] 3 id) : id = (1, 0) := by
  cases h with
  | fresh hb hc hres => simp [pickRes] at hres
  | result hb hi hres hk ha ha' =>
    simp only [logPickF, Prog.block?, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Instr.callFn.injEq,
      false_or] at hi
    obtain ⟨-, rfl, -⟩ := hi
    simp only [pickRes, beq_self_eq_true, ite_true, Option.some.injEq] at hres
    subst hres
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    cases ha' with
    | fresh => rfl
    | result hb' hi' =>
      simp only [logPickF, Prog.block?, List.getElem?_cons_zero, Option.some.injEq] at hb'
      subst hb'
      simp at hi'
    | skip hb' hc' =>
      simp only [logPickF, Prog.block?, List.getElem?_cons_zero, Option.some.injEq] at hb'
      subst hb'
      exact absurd (by decide) hc'
  | skip hb hc =>
    simp only [logPickF, Prog.block?, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact absurd (by decide) hc

/-- **Reading a logged call result through `flows` is wrong (#62).** The rule that does
(`mayResultLogs`) says `logPick` logs both of its inputs, since `pick` may return either. On the run
of `logPick` where `pick` returns `a`, which `pick` has a run for, the error logged is `a`, and `b`
is not logged, so a caller that returns `b` would be reported for an error it never logged. The
analyzer reads the result through `mustFlowsAll`, which `pick` has for neither input, and says
`logPick` logs neither. `carriesSoundB` holds for this world, so `analyze_sound` applies. -/
theorem pick_unsound :
    pickWorld.wfB = true ∧ pickWorld.mayResultLogs pickWorld.analyzeAll.logs 1 0 = true ∧
    pickWorld.mayResultLogs pickWorld.analyzeAll.logs 1 1 = true ∧
    pickWorld.mustFlowsAll 0 0 = false ∧ pickWorld.mustFlowsAll 0 1 = false ∧
    pickWorld.analyzeAll.logs 1 0 = false ∧ pickWorld.analyzeAll.logs 1 1 = false ∧
    pickWorld.carriesSoundB = true ∧
    logPickF.prog.DoneS 1 [0] ∧ pickWorld.RealFlowD 0 0 0 ∧
    logPickF.prog.LoggedR (pickWorld.RealFlowD 0) pickRes [0] 1 ∧
    ¬ logPickF.prog.LoggedR (pickWorld.RealFlowD 0) pickRes [0] 2 := by
  refine ⟨pickWorld_wf, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    ⟨Trail.entry, ⟨0, logPickBlock, none, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩,
    pick_flows_a, ?_, ?_⟩
  · refine ⟨[0], 0, logPickBlock, 3, List.suffix_refl _, rfl, rfl, by decide, ?_⟩
    refine .result (h := 0) (args := [1, 2]) (k := 0) (a := 1) rfl (by decide) rfl pick_flows_a rfl ?_
    exact .fresh rfl (by decide) rfl
  · rintro ⟨ρ, q, blk, a, hs, hq, hb, hl, hv⟩
    simp only [List.suffix_cons_iff, List.suffix_nil] at hs
    rcases hs with rfl | rfl
    · simp only [List.head?_cons, Option.some.injEq] at hq
      subst hq
      simp only [logPickF, Prog.block?, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Instr.log.injEq,
        false_or] at hl
      subst hl
      have := logPick_value hv
      simp at this
    · simp at hq

/-- `func wrap(a error) error { return a }` -/
def wrapF : Fn where
  prog := { blocks := [ { phis := [], body := [.call 1], term := .ret (some 1) } ] }
  inputs := [1]
  asks := []

def logWrapBlock : Block :=
  { phis := [], body := [.call 1, .callFn 0 [1] (some 2), .log 2], term := .ret none }

/-- `func logWrap(a error) { sink(wrap(a)) }` -/
def logWrapF : Fn where
  prog := { blocks := [logWrapBlock] }
  inputs := [1]
  asks := [0]

def wrapWorld : Sys := [wrapF, logWrapF]

/-- What `wrap` returned, on the run of `logWrap` below: its input. -/
def wrapRes (x : ValId) : Option Nat := if x == 2 then some 0 else none

/-- The run of `wrap`, which returns its input. -/
theorem wrap_flows : wrapWorld.RealFlowD 0 0 0 :=
  ⟨wrapF, 1, [0], 1, fun _ => none, rfl, rfl, Trail.entry, rfl,
    .fresh (blk := { phis := [], body := [.call 1], term := .ret (some 1) }) rfl (by decide) rfl⟩

/-- **A logged call result counts where the callee returns the input on every return.** `wrap`
returns `a` on its one return, so `mustFlowsAll` has it, and the analyzer says `logWrap` logs `a`.
The run of `logWrap` logs it, with the call result read as what `wrap` returned (`LoggedR`).
`carriesSoundB` fails here, since `carries` reads the call result as a fresh error. -/
theorem wrap_logs :
    wrapWorld.wfB = true ∧ wrapWorld.mustFlowsAll 0 0 = true ∧
    wrapWorld.analyzeAll.logs 1 0 = true ∧ wrapWorld.carriesSoundB = false ∧
    logWrapF.prog.LoggedR (wrapWorld.RealFlowD 0) wrapRes [0] 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨[0], 0, logWrapBlock, 2, List.suffix_refl _, rfl, rfl, by decide, ?_⟩
  refine .result (h := 0) (args := [1]) (k := 0) (a := 1) rfl (by decide) rfl wrap_flows rfl ?_
  exact .fresh rfl (by decide) rfl

/-- `func nilWrap(a error) error { if a == nil { return nil }; return a }`: the return under the
nil test returns no input. -/
def nilWrapF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2, cond := .nilTest 1 true },
    { phis := [], body := [], term := .ret none },
    { phis := [], body := [], term := .ret (some 1) } ] }
  inputs := [1]
  asks := []

def nilWrapWorld : Sys := [nilWrapF, logWrapF]

/-- **A return of nil does not count against carrying the input.** `nilWrap` returns `a` on every
return that is not nil, so `mustFlowsAll` has it, and the analyzer says `logWrap` logs `a`, as for
`wrap`. A rule that counted the return of nil as one that does not carry `a` would say `nilWrap`
carries nothing, and lose every wrapper of the form `if err == nil { return nil }`. -/
theorem nilWrap_logs :
    nilWrapWorld.wfB = true ∧ nilWrapWorld.flowsAll 0 0 = true ∧
    nilWrapWorld.mustFlowsAll 0 0 = true ∧ nilWrapWorld.analyzeAll.logs 1 0 = true ∧
    (nilWrapF.prog.returnBlocks.all fun r =>
      (nilWrapF.prog.returns [r]).any (nilWrapF.prog.carriesCall nilWrapWorld.mustFlowsAll 1 (nilWrapF.prog.allDefs.length + 1))) =
      false := by
  decide

/-- `func opaqueNilWrap(a error) error { if errors.Is(a, nil) { return nil }; return a }`: the
branch is a condition the rule does not read. The model has no nil operand of a φ-node, so this is
also `func wrapOut(a error) (out error) { if a != nil { out = a }; return }` with its one return
copied into each predecessor of the φ-node that the return reads, as the analyzer reads that
φ-node's nil operand (`summaryCarries`). -/
def opaqueNilWrapF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [], term := .ret none },
    { phis := [], body := [], term := .ret (some 1) } ] }
  inputs := [1]
  asks := []

def opaqueNilWrapWorld : Sys := [opaqueNilWrapF, logWrapF]

/-- **A return of nil counts nowhere, not only on the nil edge (#62).** `opaqueNilWrap` returns `a`
on every return that is not nil, so `mustFlowsAll` has it, and the analyzer says `logWrap` logs
`a`. The rule that let the return of nil off only where the input is known to be nil, on its nil
edge (`GMustGuard`), says `opaqueNilWrap` leaves `a` out there, since no edge into that return is a
nil edge, and loses the log: a caller that hands `logWrap` an error and returns it was not
reported. -/
theorem opaqueNilWrap_logs :
    opaqueNilWrapWorld.wfB = true ∧ opaqueNilWrapWorld.mustFlowsAll 0 0 = true ∧
    opaqueNilWrapWorld.analyzeAll.logs 1 0 = true ∧
    opaqueNilWrapWorld.mustFlowsGuard 0 0 = false ∧ opaqueNilWrapWorld.guardLogs.get 1 0 = false := by
  decide

/-- `func deepWrap(a error) error { if c() { return a }; return deepWrap(a) }` -/
def deepWrapF : Fn where
  prog := { blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [], term := .ret (some 1) },
    { phis := [], body := [.callFn 0 [1] (some 2)], term := .ret (some 2) } ] }
  inputs := [1]
  asks := [0]

def deepWrapWorld : Sys := [deepWrapF, logWrapF]

/-- **A wrapper that calls itself keeps what it carries.** Each return of `deepWrap` returns `a`,
itself or through the call of itself, so the greatest table that the rule keeps has it, and the
analyzer says `logWrap` logs `a`. The least table, from "carries nothing", reads the call of itself
as carrying nothing and loses it, which is why `summaryFlows` narrows `mustFlows` from every
result. -/
theorem deepWrap_logs :
    deepWrapWorld.wfB = true ∧ deepWrapWorld.mustFlowsAll 0 0 = true ∧
    deepWrapWorld.analyzeAll.logs 1 0 = true ∧
    (Table.iter (deepWrapWorld.stepBy deepWrapWorld.GMust) (deepWrapWorld.inputCount + 1)
      (deepWrapWorld.fill false)).get 0 0 = false := by
  decide

end ErrLogReturn
