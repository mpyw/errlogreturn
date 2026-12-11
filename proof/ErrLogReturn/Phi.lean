import ErrLogReturn.Sound

/-!
# Worlds for the φ rules

The former `phi_identity` spec checked one program with one φ-node of two
edges. `sound` covers every program. The worlds here are that program, and bigger
ones, each passed through the theorems:

* the program of the former spec, where the walk is right to stay silent, and where the rejected
  rule that expands a φ-node is wrong (`expand_unsound`);
* programs that the analyzer reports through a merge with three edges, and through two
  merges in a row, where `sound` says the report holds on every run that reaches the log.
-/

namespace ErrLogReturn

/-- The program of the two specs.

    s := call()          block 0
    if cond { f := call() }
    m := φ(f, s)         block 3, a merge of a new error and the one before it
    log(m)
    return s -/
def phiWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [.call 2], term := .jump 3 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [⟨3, [(1, 2), (2, 1)]⟩], body := [.log 3], term := .ret (some 1) } ]

theorem phiWorld_wf : phiWorld.wfB = true := by decide

/-- The walk is silent: the φ-node is of a block before the log call, so it stands for
itself, and `s` is not it. -/
theorem identity_silent : phiWorld.reports = [] := by decide

/-- The silence costs a report. When `m` took the edge of `s`, it logged `s` and the
return hands it back: `MissedWhenEdgeWasShared` of the former `phi_identity` spec. -/
theorem identity_misses :
    phiWorld.reports = [] ∧
    ∃ σ, Trail phiWorld σ ∧ σ.head? = some 3 ∧ phiWorld.Same σ σ 3 := by
  refine ⟨identity_silent, [3, 2, 0], ?_, rfl, ?_⟩
  · exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)
  · refine ⟨List.suffix_refl _, 1, (1, 0), by decide, by decide, by decide⟩

/-- The log call after the merge, on the shared error:

    s := call()
    if cond { f := call() }
    m := φ(f, s)         block 3, a merge of a new error and the one before it
    log(s)               in the block of the merge
    return m -/
def afterWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1], term := .branch 1 2 },
    { phis := [], body := [.call 2], term := .jump 3 },
    { phis := [], body := [], term := .jump 3 },
    { phis := [⟨3, [(1, 2), (2, 1)]⟩], body := [.log 1], term := .ret (some 3) } ]

theorem afterWorld_wf : afterWorld.wfB = true := by decide

/-- The second miss. The log call is in the block of the merge, so the walk from it never
enters the merge, and `m` stands for itself, which `s` is not. When the merge took the edge of
`s`, the log call logged `s` and the return hands `m`, which is `s`, back:
`MissedWhenSharedLoggedAfterMerge` of the former `phi_identity` spec. -/
theorem identity_misses_after :
    afterWorld.wfB = true ∧ afterWorld.reports = [] ∧
    ∃ σ, Trail afterWorld σ ∧ σ.head? = some 3 ∧ afterWorld.Same σ σ 1 := by
  refine ⟨afterWorld_wf, by decide, [3, 2, 0], ?_, rfl, ?_⟩
  · exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)
  · refine ⟨List.suffix_refl _, 3, (1, 0), by decide, by decide, by decide⟩

/-- **The rejected rule is wrong.** Expanding a φ-node that no walk entered to all of its
edges reports this log call, and the run that took the edge of the new error logs that
error and returns `s`. usememos/memos `store/attachment.go` was reported for this shape.
It replaced the former `phi_expand` spec. -/
theorem expand_unsound :
    phiWorld.wfB = true ∧ (3, 0) ∈ phiWorld.expandReports ∧
    ∃ σ, Trail phiWorld σ ∧ σ.head? = some 3 ∧ ¬ phiWorld.Same σ σ 3 := by
  refine ⟨phiWorld_wf, by decide, [3, 1, 0], ?_, rfl, ?_⟩
  · exact Trail.step (Trail.step Trail.entry (by decide)) (by decide)
  · rintro ⟨_, w, id, h1, h2, h3⟩
    have e1 : phiWorld.returns [3, 1, 0] = some 1 := by decide
    have e2 : phiWorld.val [3, 1, 0] 3 = some (2, 1) := by decide
    have e3 : phiWorld.val [3, 1, 0] 1 = some (1, 0) := by decide
    rw [e1] at h1
    cases h1
    rw [e2] at h2
    cases h2
    rw [e3] at h3
    exact absurd h3 (by decide)

/-- A log call, then a merge of three edges that the walk enters after it, and a return
of the merge:

    s := call(); log(s)
    if cond { x := call(); if cond { y := call() } }
    m := φ(s, y, x)      three edges
    return m -/
def threeWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1, .log 1], term := .branch 1 2 },
    { phis := [], body := [.call 2], term := .branch 3 4 },
    { phis := [], body := [], term := .jump 5 },
    { phis := [], body := [.call 3], term := .jump 5 },
    { phis := [], body := [], term := .jump 5 },
    { phis := [⟨4, [(2, 1), (3, 3), (4, 2)]⟩], body := [], term := .ret (some 4) } ]

/-- Two merges in a row: the return hands back the second, which takes the first, which
takes the logged value on the edge of the walk. -/
def nestedWorld : Prog where
  blocks := [
    { phis := [], body := [.call 1, .log 1], term := .branch 1 2 },
    { phis := [], body := [.call 2], term := .branch 3 4 },
    { phis := [], body := [], term := .jump 5 },
    { phis := [], body := [.call 3], term := .jump 5 },
    { phis := [], body := [], term := .jump 5 },
    { phis := [⟨4, [(2, 1), (3, 3), (4, 2)]⟩], body := [], term := .branch 6 7 },
    { phis := [], body := [], term := .jump 8 },
    { phis := [], body := [.call 5], term := .jump 8 },
    { phis := [⟨6, [(6, 4), (7, 5)]⟩], body := [], term := .ret (some 6) } ]

theorem threeWorld_wf : threeWorld.wfB = true := by decide
theorem nestedWorld_wf : nestedWorld.wfB = true := by decide

/-- The walk reports the log call through the merge of three edges, and through two merges.
`sound` turns each report into what happens on every run. -/
theorem merge_reports_hold :
    (∃ r ∈ threeWorld.reports, r.chain = [4, 1]) ∧
    (∃ r ∈ nestedWorld.reports, r.chain = [6, 4, 1]) ∧
    (∀ r ∈ threeWorld.reports, ∀ σ, Trail threeWorld σ → σ.head? = some r.site.1 →
      Trail threeWorld (r.steps ++ σ) ∧ threeWorld.Same σ (r.steps ++ σ) r.logged) ∧
    (∀ r ∈ nestedWorld.reports, ∀ σ, Trail nestedWorld σ → σ.head? = some r.site.1 →
      Trail nestedWorld (r.steps ++ σ) ∧ nestedWorld.Same σ (r.steps ++ σ) r.logged) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro r hr σ hσ hb
    exact sound (wfB_sound threeWorld_wf) hr hσ hb
  · intro r hr σ hσ hb
    exact sound (wfB_sound nestedWorld_wf) hr hσ hb

end ErrLogReturn
