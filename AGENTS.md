# Repository instructions

errlogreturn is a Go analyzer that reports errors logged and returned along one path. Prefer silence when evidence is incomplete: a false report is more costly than a missed duplicate log. The detailed analysis, its rejected designs, and test cases are recorded in [implementation notes](design/implementation.md). Read the relevant section before changing detection, diagnostics, or fixes.

Run `go test ./...` for Go changes and `./test_all.sh` before claiming the full repository gate passes. Keep the README and analyzer behavior in sync.

`proof/` holds the Lean proofs of the analysis: the model of the path walk, the theorems about it, and `elrmodel`, the model as a program that the Go tests ask. Read the [lean-proofs skill](.agents/skills/lean-proofs/SKILL.md) before changing it, or before changing the walk in `internal/check.go` that it ports. `./proof/verify.sh` builds the proofs and checks their axioms, and `go test -tags leanmodel ./...` with `ELR_LEAN_MODEL` set to `proof/.lake/build/bin/elrmodel` compares the analyzer with the model. `scripts/controls.sh` seeds a bug in each and requires a check to catch it. The fresh-value rule is proved over programs with loops. The loop-exit rule is proved on the retry loop, with a counter that steps by 1 against a constant bound: [#55](https://github.com/mpyw/errlogreturn/issues/55).
