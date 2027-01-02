// Package internal implements the errlogreturn analysis.
//
// The analysis is a taint analysis over SSA. An error value is the source,
// and it has two exits: a logger, and a return statement. A report is made
// when one value reaches both on a single path.
//
// Each function is summarized by two facts about its inputs: which results an
// input may carry into, and which inputs it logs on every path that returns.
// Summaries cross package boundaries as analysis facts, so a helper that logs
// its argument is recognized wherever it is called, and a user-written logger
// wrapper needs no configuration.
//
// Every judgement leans toward silence. An unknown callee logs nothing and
// carries only its error arguments into an error result, a helper counts as
// logging only when every path logs, and a logging call whose level cannot be
// read is not a log.
package internal

import (
	"errors"
	"go/types"
	"slices"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/ctrlflow"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/srcssa"
	"github.com/mpyw/errlogreturn/internal/typeutil"
)

// ErrRunWithoutSSA is returned by Run when the pass carries no ctrlflow
// result, which the SSA is built with. It means the analyzer was
// registered without its requirement.
var ErrRunWithoutSSA = errors.New("errlogreturn: ctrlflow result missing")

// ErrRunWithoutInspector is returned by Run when the pass carries no inspect
// result, which means the analyzer was registered without its requirement.
var ErrRunWithoutInspector = errors.New("errlogreturn: inspect result missing")

// Run analyzes one package.
func Run(pass *analysis.Pass, cfg Config) (any, error) {
	cfgs, ok := pass.ResultOf[ctrlflow.Analyzer].(*ctrlflow.CFGs)
	if !ok {
		return nil, ErrRunWithoutSSA
	}
	insp, ok := pass.ResultOf[inspect.Analyzer].(*inspector.Inspector)
	if !ok {
		return nil, ErrRunWithoutInspector
	}
	c := newChecker(pass, insp, cfg)
	for _, p := range c.directives.Problems() {
		pass.Report(analysis.Diagnostic{Pos: p.Pos, Message: p.Message})
	}

	fns := srcssa.Build(pass, cfgs)
	for _, fn := range fns {
		c.summary(fn)
	}
	runExport(c, fns)
	for _, fn := range fns {
		c.check(fn)
	}
	// Every function the pass reports on is seen in full, in a package's
	// test variant as in the ordinary one, so an ignore that silenced
	// nothing here silences nothing anywhere.
	for _, pos := range c.directives.Unused() {
		pass.Reportf(pos, "unused errlogreturn:ignore directive")
	}
	return nil, nil
}

// runExport publishes the summary of every named function, and the sink
// declarations that have no body to summarize.
//
// A summary that says nothing is still published when a caller would guess
// otherwise. With no fact, a caller in another package takes an error result
// to carry the error arguments, which is wrong for a helper that translates
// an error into a sentinel.
func runExport(c *checker, fns []*ssa.Function) {
	for _, fn := range fns {
		obj, ok := fn.Object().(*types.Func)
		if !ok || obj.Pkg() != c.pass.Pkg {
			continue
		}
		s := c.summary(fn)
		n := len(fn.Params)
		var fields []FactFieldFlow
		for _, ff := range s.fields {
			if ff.In < n {
				fields = append(fields, ff)
			}
		}
		f := &Fact{FlowsTo: s.flows[:n], Logs: s.logs[:n], Writes: s.writes[:n], FieldFlows: fields, Sink: c.directives.Sink(obj)}
		// Must says something only beside a write, which it qualifies, so
		// it is exported with the writes and renders nothing of its own.
		if slices.Contains(s.must[:n], true) {
			f.Must = s.must[:n]
		}
		if f.Sink || f.meaningful() || runGuessWrong(fn, f) {
			c.factAdd(obj, f)
		}
	}
	c.factExport()
	// The sinks left are methods of interfaces.
	for _, obj := range c.directives.Sinks() {
		if c.factOf(obj) == nil {
			c.pass.ExportObjectFact(obj, &Fact{Sink: true})
		}
	}
}

// runGuessWrong reports whether a caller with no fact about fn would say that
// an error result carries a parameter that f says it does not. The guess
// covers every parameter an error can be passed to.
func runGuessWrong(fn *ssa.Function, f *Fact) bool {
	res := fn.Signature.Results()
	for j := range min(res.Len(), 64) {
		if !typeutil.IsError(res.At(j).Type()) {
			continue
		}
		for i, p := range fn.Params {
			if typeutil.TakesError(p.Type()) && f.FlowsTo[i]&(1<<j) == 0 {
				return true
			}
		}
	}
	return false
}
