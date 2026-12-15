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
// which is what the loop-exit rule reads (proof/ErrLogReturn/Loop.lean). Some swap two
// errors round a loop, prev, cur = cur, mk(), where a φ-node reads a φ-node of a block
// on a cycle with its own (swap_unsound in proof/ErrLogReturn/Fresh.lean). The
// comparison leaves out one kind of program, and counts it: one whose walk the
// analyzer would give up for its step budget, which the model does not
// (reportsWithin_eq).
//
// The walk test and the summary test each end with a subtest, MatchesRuns, which is the
// oracle: oracle_test.go runs the programs, and leanOracle and summaryOracle check the runs.
// The model's theorems hold for its semantics of a program, where a
// run is a path along the edges and a condition may go either way. The oracle holds the model
// and the analyzer to what the Go program does. It builds the generated packages into a
// module of their own, with a logger and a return that record the error they get
// (testdata/oracle/rt), and runs every function on every choice of c() and of the start of each
// counted loop, up to a budget of c() calls. Each report must have a run that logs the error at
// its log call and returns it at its return. Where the summary says a helper logs an input,
// every run logs it, and where a run returns an input, flows says it may reach the result. The
// oracle runs generated code only, but run it where a program may run: locally, in a sandbox
// with no network.
package leanwalk
