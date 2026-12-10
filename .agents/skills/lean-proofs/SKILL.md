---
name: lean-proofs
description: "Write or change the Lean proofs in errlogreturn's proof/ directory, or port a piece of the analysis to Lean. Read before adding a theorem, changing a definition that Main.lean exposes, changing the path walk in internal/check.go, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, `native_decide` or `implemented_by` is used, and every theorem rests on the standard axioms only. This skill covers what no script can judge, which is whether a theorem says anything.

The proofs port the analysis, not the framework: the semantics of a program is its SSA form, which `Prog.val` defines as the value a run holds. Everything that is not a port is stated in the theorem or in the doc comment of its file.

## Say what the model leaves out

A theorem about every program covers the programs of its model, and no more. Say which ones are left out, in the doc comment of the file and in the PR. Today the model holds the programs with no cycle in the graph, with an opaque condition at each branch, and with the walk of one function. A loop, a call to another function, and the nil edge of `summaryNilEdge` are not in it. For a loop the walk needs more than a longer proof: the analyzer resolves a φ-node of a header that the walk enters later than the log, and the `fresh` rule decides what a value defined again is (its former spec `fresh_value` is readable at commit 6775fbe). A theorem about a cyclic graph needs its own definition of a run, not a longer trail.

## Prove the form that refutes the rejected rule

`sound` says that a report holds on every run that reaches the log call, whatever happened before it. The weaker statement, that some run logs and returns the same error, is true of the rejected rule that expands a φ-node in the program where that rule reports a false report, since another run is genuine. Pick the form that the rejected rule fails, and check that it does: `Phi.expand_unsound` is the program and the run.

## Pair a rule with its counterexample

Each rule that replaced another has a world where the old rule is wrong, passed through the definitions: `expand_unsound` for the φ-node that no walk entered, `may_unsound` and `merge_any_edge_unsound` for the helper summary. The world is a concrete program that `decide` checks as well-formed, and the run that breaks the old rule is a trail. A rule without its counterexample is a rule that a reader can't tell from a guess.

Pair a miss with its theorem too. A rule that stays silent must say so: `identity_silent` and `identity_misses` hold the one program where the walk gives up a report.

## Make well-formedness decidable

A predicate that a generated program must meet is a hypothesis of every theorem. `Prog.wfB` is the check, and `wfB_sound` proves that it implies `WF`. The Go extractor feeds the model only what `elrmodel` answers `wellFormed` to, and fails loudly on the SSA it can't render, such as a loop, so that no program reaches a theorem that its hypotheses don't cover. A theorem may not assume what no check enforces.

## Scope a witness to the theorem

A witness is a concrete world that meets the hypotheses and is passed through the theorem itself, so that its conclusion holds for it (`merge_reports_hold` applies `sound` to a merge of three edges and to two merges in a row). A separate example that never calls the theorem doesn't show the hypotheses can be met. `mustLogs_nonvacuous` does the same for the summary: a helper that the summary says logs.

## Port apart from what it is compared with

Port the walk from `internal/check.go`, with the name of the Go function in each doc comment: `checkWalk.enter` for `Prog.resolved`, `checkShares` for `Report.chain`, `summaryLogs` for `allPaths`. Define a run, `Prog.val`, from what SSA means and not from the walk, since a run built from the walk agrees with it by construction and soundness then proves nothing. Don't change a ported definition to make a proof easier. Prove a lemma about it instead.

## Test both sides of every theorem

| Link | Compared with | Test |
| --- | --- | --- |
| The proofs | The model, for every program | `proof/verify.sh` |
| The model | The Go analyzer, on generated programs | `internal/leanwalk`, build tag `leanmodel`, through `proof/Main.lean` |
| The SSA the extractor reads | The Go source it was built from | The generator renders Go and the extractor reads the SSA that `buildssa` makes of it |

Expose the model in `Main.lean`. Seed a bug in `scripts/controls.sh` that each test must catch, in the Go code and in the Lean model. A bug in the model that the proofs pin fails `lake build`, so seed the one that the proofs hold for any value of, such as what `Main.lean` prints.

A generator must vary every input the code branches on: the number of edges of a merge, nested merges, a log before and after a merge, a merge the return reads and one the log reads, and a return of another error. Give it a floor that fails the test when a shape is never generated. Without the floor, a branch that no input reaches passes every run. A missing model binary fails the test, so that a CI job that forgot to build it doesn't pass.

## What Lean can't reach

Lean proves facts about the model. Whether the model matches the code is settled by the `leanmodel` tests, on the programs the generator reaches. Whether the SSA the extractor renders is the SSA of the source is settled by reading it from `buildssa`, not by building it. When someone asks whether the proofs are enough, answer for each link, and say which one covers each claim.
