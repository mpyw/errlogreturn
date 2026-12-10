# Formal specs

Machine-checked statements about the analysis, written in [FSL](https://github.com/ymm-oss/fsl) and verified with `fslc`. They are documentation that cannot drift. `./verify.sh` re-runs them, and CI runs it on every push.

They check the **design**, not the implementation. Each one models a rule against what happens at run time. A counterexample means the rule reports an error that was never logged. Confirming that the Go code follows the rule takes the fixtures under `testdata/src/paths`.

## What is proved

| Spec | Claim |
| --- | --- |
| `fresh_value.fsl` | A value defined again after the log is a new value. A loop never matches one iteration's logged error with the next one's returned error. Every error logged and returned in one iteration is still reported |
| `phi_identity.fsl` | A φ-node the path has not resolved is compared by identity. The rule never reports an error that was not logged. It never reads the edge a merge took unless a walk from a log entered that merge. A merge the walk enters after the log is still resolved and reported |
| `must_log.fsl` | A helper counts as logging only when every returning path logs its argument, or knows it is nil. A helper that logs a merge of its argument and another error does not count. Whenever that summary says "logs" and the error is not nil, the helper logged it |
| `loop_exit.fsl` | What the loop rule relies on. The rule does not take the loop's exit when the guard that leads to the log fails on the counter's last value. Then the loop never exits right after a log, so the walk's exit is one the program cannot take. When the guard lets the last attempt log, the exit is real and the report is genuine |

Each of them also witnesses what it gives up. `phi_identity.fsl` misses a report when the φ-node took the shared edge. `must_log.fsl` misses a recursive helper, whose recursive call reads an empty summary. It also misses a merge that took the argument's edge.

## The four replaced rules

Each models the rule that the matching proved spec replaced. Each holds one `reachable` that negates the property the old rule breaks. Its witness is the false report, and that report is the reason for the change.

| Spec | Rule it models | Witness |
| --- | --- | --- |
| `fresh_value_naive.fsl` | SSA values are compared, and nothing else | An error logged in one iteration matches the new error returned in the next. woodpecker's `cli/pipeline/purge.go` was reported for this |
| `phi_expand.fsl` | An unresolved φ-node stands for all of its edges | The new error is logged through the φ-node, and returning the shared error is reported. usememos/memos `store/attachment.go` was reported for this shape |
| `must_log_may.fsl` | A helper logs its argument when some path does | A helper that logs only under another condition logs nothing, and the caller is still reported |
| `loop_exit_naive.fsl` | The walk follows every edge after the log | A retry loop logs each failed attempt and breaks on the last. The walk leaves through the loop condition, and the final return of the unlogged last error is reported |

## Running them

```bash
./verify.sh
```

The script reads each verdict from `fslc`'s JSON, never from its exit code. The proved specs must be `proved` under induction. The four replaced rules have no invariant left to prove, so they run as a bounded check to depth 8, and must be `verified`. An unwitnessed reachable makes that run fail. A spec in the directory that is named in neither list fails the run.

## Proved for every program

A spec checks one program. [`proof/`](../proof) proves the same rules for every program of its model, in Lean: the graphs with no cycle, each φ-node with any number of edges, merges inside merges. The specs stay as the picture of each rule.

| Spec | Lean theorem | File |
| --- | --- | --- |
| `phi_identity.fsl` | `sound`: a report holds on every run that reaches the log call. `identity_misses`: the report it gives up | `Sound.lean`, `Phi.lean` |
| `phi_expand.fsl` | `expand_unsound`: the rule reports a log call whose run returns another error | `Phi.lean` |
| `must_log.fsl` | `mustLogs_sound`: every run that reaches a return has logged what the summary says. `merge_any_edge_unsound`: the `Merged` shape | `MustLog.lean` |
| `must_log_may.fsl` | `may_unsound`: a log on one path of two | `MustLog.lean` |
| `fresh_value*.fsl`, `loop_exit*.fsl` | Not yet: the model has no cycle. Loops are the next step of [#55](https://github.com/mpyw/errlogreturn/issues/55) | |
