// Package leanmodel runs the Lean model of the analyzer, proof/Main.lean, for
// the differential tests that hold the Go code to it.
//
// The tests that use it build with the leanmodel tag, and need ELR_LEAN_MODEL
// set to the built elrmodel binary. Under the tag a missing binary fails the
// test: a differential test that skips proves nothing.
package leanmodel
