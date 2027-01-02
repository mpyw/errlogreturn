package errlogreturn_test

import (
	"encoding/gob"
	"io"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/errlogreturn"
	"github.com/mpyw/errlogreturn/internal/facttest"
)

func TestAnalyzer(t *testing.T) {
	facttest.Run(t, analysistest.TestData(), errlogreturn.Analyzer, "basic", "helpers", "paths", "zerologuse", "zapuse", "logrususe",
		"crosspkg", "directives", "generated", "generics", "regress", "recursive", "coverage", "linedirective", "sinkplacement", "wprobe", "r68", "aliaswrites")
}

func TestSinksFlag(t *testing.T) {
	if err := errlogreturn.Analyzer.Flags.Set("sinks", "sinkflag.Report, (sinkflag.Client).Send, (*sinkflag.Value).Push, (sinkflag.Gen[T]).Emit, (sinkflag.Gen[T]).Put"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = errlogreturn.Analyzer.Flags.Set("sinks", "") })
	facttest.Run(t, analysistest.TestData(), errlogreturn.Analyzer, "sinkflag")
}

// TestFactTypes checks what a driver needs of each fact type before it can
// carry one to another package: a valid declaration, and a value gob encodes.
func TestFactTypes(t *testing.T) {
	if err := analysis.Validate([]*analysis.Analyzer{errlogreturn.Analyzer}); err != nil {
		t.Fatal(err)
	}
	for _, f := range errlogreturn.Analyzer.FactTypes {
		f.AFact()
		if err := gob.NewEncoder(io.Discard).Encode(f); err != nil {
			t.Errorf("%T: %v", f, err)
		}
	}
}
