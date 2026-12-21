package internal

import (
	"errors"
	"go/token"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/ctrlflow"
)

func TestRunWithoutSSA(t *testing.T) {
	pass := &analysis.Pass{Fset: token.NewFileSet(), ResultOf: map[*analysis.Analyzer]any{}}
	if _, err := Run(pass, Config{}); !errors.Is(err, ErrRunWithoutSSA) {
		t.Errorf("Run without ctrlflow = %v", err)
	}
}

func TestRunWithoutInspector(t *testing.T) {
	pass := &analysis.Pass{Fset: token.NewFileSet(), ResultOf: map[*analysis.Analyzer]any{ctrlflow.Analyzer: &ctrlflow.CFGs{}}}
	if _, err := Run(pass, Config{}); !errors.Is(err, ErrRunWithoutInspector) {
		t.Errorf("Run without inspect = %v", err)
	}
}
