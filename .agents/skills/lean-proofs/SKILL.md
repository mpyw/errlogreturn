---
name: lean-proofs
description: "Write or change the Lean proofs in errlogreturn's proof/ directory, or port a piece of the analysis to Lean. Read before adding a theorem, changing a definition that Main.lean exposes, changing the path walk in internal/check.go, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, `native_decide` or `implemented_by` is used, and every theorem rests on the standard axioms only. This skill covers what no script can judge, which is whether a theorem says anything.

The proofs port the analysis, not the framework: the semantics of a program is its SSA form, which `Prog.val` defines as the value a run holds. Everything that is not a port is stated in the theorem or in the doc comment of its file.

## Say what the model leaves out

A theorem about every program covers the programs of its model, and no more. Say which ones are left out, in the doc comment of the file and in the PR. Today the model holds the programs of one function, with an opaque condition at each branch, and with cycles: a loop is a path that goes back to a block it has entered. A counter that a loop head steps by a constant, and the branch that compares it with a constant (`Cond`, `Counter`), are in it, and `Loop.lean` ports `loop.Exits` for them. A bound that is handed in, a counter kept in memory, and a guard on two counters are not, so `Retry.lean` proves the loop-exit rule on a retry loop and no more. A call to another function of a system is in it (`Instr.callFn`, `Sys.lean`), and so is a call of the function itself (`Instr.callSelf`). So is the result of a call: `Prog.val` reads it as a fresh error, and `Prog.ValR` (`Flows.lean`) as the input that the callee returned, which a run of the callee must have. The `flows` field is proved against that (`Sys.flows_sound`). The analyzer departs from the model twice, and each is a theorem: it fills `flows` while a call back into the function reads it (`inPlace_miss`, [#65](https://github.com/mpyw/errlogreturn/issues/65)), and it reads a logged call result by may-flow for `logs`, a must field (`pick_unsound`, [#62](https://github.com/mpyw/errlogreturn/issues/62)), so `Sys.logs_sound` assumes `carriesSoundB`. The `writes` field is in a model of its own (`Writes.lean`): a writer is its memory instructions in block order, with no edges, since `summaryWrites` reads none. A run there is any set of them, which holds every path. Memory the function did not allocate is read by access path, as a summary names it, so a value stored there and loaded back is not followed: the analyzer covers a pointer stored there by `lose`, and an interface it does not. A pointer returned by a call, `append`, maps, channels and closures are not in it. `WSys.writes_sound` assumes no φ-node of pointers, a variable that holds an input holds nothing else, and no interface stored in local memory (`Writer.soundB`), and the analyzer misses a write where each fails (`phi_miss`, `alias_miss`, `ifaceStore_miss`), and where a call back into a function being summarized hands it an interface (`iface_miss`), all [#68](https://github.com/mpyw/errlogreturn/issues/68). A comparison of an error with nil (`Cond.nilTest`) is in it, and the walk reads it as opaque, but the summary reads it when the error is an input (`summaryNilEdge`). `MustLog.lean` and `Sys.lean` are about the programs with no cycle of their own (`Prog.Forward`), and say so: a cycle through calls between functions is in `Sys.lean`, a cycle of blocks is not.

A cycle needs more than a longer proof, and the model does three things for it. A call has the identity of the run it ran in (`Ident`: the call and the length of the run before it), so a call in a loop is a different error each time: this is the ground truth of the fresh-value rule (`fresh_new`). A run is a path from the entry along edges (`Trail`), and `Dom`, not an enumerated list of paths, says what a block that is on every path to another is. And a φ-node of a loop head that reads another φ-node of the head, as `prev, cur = cur, mk()` does, is outside the model (`WF.phiScc`): the analyzer resolves both by one edge and is wrong on it (`swap_unsound`), and the differential test leaves such a program out and counts it. The loop-exit rule reads a counter, which the proof states on one loop and the generator varies over many: a theorem on a loop whose bound is a variable cannot be run by `decide`, which refuses a free variable inside a program, so `retry_run` is for every bound and `loop_exit` checks the analyzer on the bounds 1 to 4.

The analyzer's walk gives up after `checkMaxSteps` blocks. The model walks every path, so a theorem about the analyzer's output has the budget as a hypothesis (`reportsWithin_eq`, `withinBudget`), and the differential test leaves out a program that is past it.

## Prove the form that refutes the rejected rule

`sound` says that a report holds on every run that reaches the log call, whatever happened before it. The weaker statement, that some run logs and returns the same error, is true of the rejected rule that expands a φ-node in the program where that rule reports a false report, since another run is genuine. Pick the form that the rejected rule fails, and check that it does: `Phi.expand_unsound` is the program and the run.

## Pair a rule with its counterexample

Each rule that replaced another has a world where the old rule is wrong, passed through the definitions: `expand_unsound` for the φ-node that no walk entered, `may_unsound` and `merge_any_edge_unsound` for the helper summary, `nil_side_unsound` for the side of a nil test. The world is a concrete program that `decide` checks as well-formed, and the run that breaks the old rule is a trail. A rule without its counterexample is a rule that a reader can't tell from a guess.

Pair a miss with its theorem too. A rule that stays silent must say so: `identity_silent`, `identity_misses` and `identity_misses_after` hold the programs where the walk gives up a report, and `recursive_miss` the helper that the summary gives up, and `mutual_miss` and `order_matters` the helpers that call each other, which the summary reads as logging nothing whichever is met first. A miss is a world where the run is genuine, and the rule is silent. For a call that the rule does not follow, that takes a semantics of the call: a run has a depth (`Prog.Done`), and `mustLogsOpt_sound` proves, by induction on the depth, that the rule that assumes the summary it builds is sound. The analyzer's rule is below it. For calls between functions `Sys.logs_sound` is the composition theorem: a summary that the rule accepts when it reads itself is sound at every call depth, and `Sys.analyze_sound` says the summary that the analyzer stores is such a summary, whatever order the functions are met in.

## Make well-formedness decidable

A predicate that a generated program must meet is a hypothesis of every theorem. `Prog.wfB` is the check, and `wfB_sound` proves that it implies `WF`. The Go extractor feeds the model only what `elrmodel` answers `wellFormed` to, and fails loudly on the SSA it can't render, such as a φ-node with a nil operand, so that no program reaches a theorem that its hypotheses don't cover. A theorem may not assume what no check enforces.

## Scope a witness to the theorem

A witness is a concrete world that meets the hypotheses and is passed through the theorem itself, so that its conclusion holds for it (`merge_reports_hold` applies `sound` to a merge of three edges and to two merges in a row). A separate example that never calls the theorem doesn't show the hypotheses can be met. `mustLogs_nonvacuous` does the same for the summary: a helper that the summary says logs.

## Port apart from what it is compared with

Port the walk from `internal/check.go`, with the name of the Go function in each doc comment: `checkWalk.enter` for `Prog.resolved`, `checkShares` for `Report.chain`, `summaryLogs` for `allPaths`. Define a run, `Prog.val`, from what SSA means and not from the walk, since a run built from the walk agrees with it by construction and soundness then proves nothing. Don't change a ported definition to make a proof easier. Prove a lemma about it instead.

## Test both sides of every theorem

| Link | Compared with | Test |
| --- | --- | --- |
| The proofs | The model, for every program | `proof/verify.sh` |
| The model's walk | The Go analyzer, on generated programs | `internal/leanwalk`, `TestAnalyzerAgreesWithLean`, build tag `leanmodel`, through `proof/Main.lean` |
| The model's summary | The Go analyzer, on generated clusters of helpers that call each other, and two callers of each input | `internal/leanwalk`, `TestSummaryAgreesWithLean`: the analyzer reports the call exactly when `Sys.analyzeAll` (the analyzer's order of summarizing) says the input is logged, and the log of the result exactly when `Sys.flowsAll` says the input may reach it. A cluster that keeps a call result has no cycle, since the model does not port #65 |
| The model's `writes` | The Go analyzer, on generated clusters of writers that call each other | `internal/leanwalk`, `TestWritesAgreesWithLean`: the paths the analyzer's fact lists below each parameter are the paths `WSys.stored` lists, as sets |
| The model and the analyzer | What the generated programs do when they run | `internal/leanwalk`, the `MatchesRuns` subtests of the walk and summary tests (`oracle_test.go` runs the programs, and `leanOracle` in `lean_test.go` and `summaryOracle` in `summary_test.go` check the runs): each report has a run that logs the error and returns it at the same lines, each genuine log call of a program with no counted loop has a run, `logs` holds on every run where `carriesSoundB` holds, and `flows` covers every input a run returns. A run is every choice of `c()` and of a counted loop's start, within a budget of calls. A trail is not a run: a branch that a counter rules out is a trail, and the walk reports a log there (#70) |
| The SSA the extractor reads | The Go source it was built from | The generator renders Go and the extractor reads the SSA that `buildssa` makes of it |

Expose the model in `Main.lean`. Seed a bug in `scripts/controls.sh` that each test must catch, in the Go code and in the Lean model. A bug in the model that the proofs pin fails `lake build`, so seed the one that the proofs hold for any value of, such as what `Main.lean` prints.

A generator must vary every input the code branches on: the number of edges of a merge, nested merges, a log before and after a merge, a merge the return reads and one the log reads, a return of another error, a loop whose body logs, returns, or hands its error to the return after it, a counted loop whose guard decides whether the last attempt logs, and, for a helper, a test of a parameter against nil written either way round, a second parameter, and a call of a helper of its cluster, itself included, so that clusters call each other. Give it a floor that fails the test when a shape is never generated. Without the floor, a branch that no input reaches passes every run. A missing model binary fails the test, so that a CI job that forgot to build it doesn't pass.

## What Lean can't reach

Lean proves facts about the model. Whether the model matches the code is settled by the `leanmodel` tests, on the programs the generator reaches. Whether the SSA the extractor renders is the SSA of the source is settled by reading it from `buildssa`, not by building it. When someone asks whether the proofs are enough, answer for each link, and say which one covers each claim.
