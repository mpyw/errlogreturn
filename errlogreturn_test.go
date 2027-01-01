package errlogreturn_test

import (
	"testing"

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
