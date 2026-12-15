// Package leanwalk holds the analyzer's forward path walk to its Lean model.
//
// Its test, built with the leanmodel tag, generates random Go functions,
// runs the analyzer on them, and runs the Lean model, proof/Main.lean, on the
// SSA that Go built for each. Both must report the same log calls. The test
// needs ELR_LEAN_MODEL set to the built elrmodel binary:
//
//	ELR_LEAN_MODEL=proof/.lake/build/bin/elrmodel go test -tags leanmodel ./internal/leanwalk
//
// ELR_LEAN_SEED and ELR_LEAN_PROGRAMS pick the programs and how many there
// are.
//
// A second test, TestSummaryAgreesWithLean, does the same for the summary of what a helper
// logs (internal/summary.go, proof/ErrLogReturn/MustLog.lean). Each generated helper has a
// caller for each of its error parameters, which the analyzer reports exactly when the
// helper's summary says the parameter is logged, and the model must say the same.
// ELR_LEAN_SUMMARIES says how many helpers there are.
//
// A third, TestWritesAgreesWithLean, does the same for the summary of what a function
// writes (summaryWrites, proof/ErrLogReturn/Writes.lean). It reads the analyzer's summary off
// the fact the analyzer exports, and the model's off WSys.stored, and the paths below each
// parameter must be the same. ELR_LEAN_WRITERS says how many writers there are.
//
// The functions have loops. Most run on a condition that nothing decides; some run a
// counter from a parameter to a constant, and an if in them may test the counter,
// which is what the loop-exit rule reads (proof/ErrLogReturn/Loop.lean). The comparison
// leaves out two kinds of program, and counts them: one with a φ-node that reads
// a φ-node of a block on a cycle with its own, where the analyzer is wrong
// (swap_unsound in proof/ErrLogReturn/Fresh.lean), and one whose walk the
// analyzer would give up for its step budget, which the model does not
// (reportsWithin_eq).
package leanwalk
