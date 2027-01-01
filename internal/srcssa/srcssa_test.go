package srcssa_test

import (
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/analysis/passes/ctrlflow"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/srcssa"
)

// TestBuildAgreesWithBuildssa builds packages of the standard library, of
// x/tools and of this module both ways. The functions must be the same, in the
// same order, with the same instructions, and name the same functions.
func TestBuildAgreesWithBuildssa(t *testing.T) {
	t.Parallel()
	funcs := 0
	a := &analysis.Analyzer{
		Name:     "srcssatest",
		Doc:      "compares srcssa with buildssa",
		Requires: []*analysis.Analyzer{buildssa.Analyzer, ctrlflow.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			want := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA).SrcFuncs
			got := srcssa.Build(pass, pass.ResultOf[ctrlflow.Analyzer].(*ctrlflow.CFGs))
			if len(got) != len(want) {
				t.Errorf("%s: %d functions, want %d", pass.Pkg.Path(), len(got), len(want))
				return nil, nil
			}
			for i := range want {
				if g, w := render(got[i]), render(want[i]); g != w {
					t.Errorf("%s differs:\n%s\nwant:\n%s", want[i], g, w)
				}
			}
			funcs += len(want)
			return nil, nil
		},
	}
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax},
		"net/http", "go/types", "slices", "encoding/json", "golang.org/x/tools/go/ssa", "github.com/mpyw/errlogreturn/...")
	if err != nil {
		t.Fatal(err)
	}
	if packages.PrintErrors(pkgs) > 0 {
		t.Fatal("packages do not load")
	}
	g, err := checker.Analyze([]*analysis.Analyzer{a}, pkgs, &checker.Options{Sequential: true})
	if err != nil {
		t.Fatal(err)
	}
	for _, root := range g.Roots {
		if root.Err != nil {
			t.Error(root.Err)
		}
	}
	if funcs < 2500 {
		t.Errorf("compared %d functions, want at least 2500", funcs)
	}
}

// render writes the body of fn, and how each function that it names was made.
// A method is made on demand by srcssa alone, which changes nothing else.
func render(fn *ssa.Function) string {
	var b strings.Builder
	_, _ = fn.WriteTo(&b) // a Builder never fails
	for _, block := range fn.Blocks {
		for _, instr := range block.Instrs {
			for _, op := range instr.Operands(nil) {
				if f, ok := (*op).(*ssa.Function); ok {
					b.WriteString(f.String() + " " + f.Signature.String() + " " + strings.TrimSuffix(f.Synthetic, " (on demand)"))
					if f.Blocks == nil {
						b.WriteString(" no body")
					}
					b.WriteString("\n")
				}
			}
		}
	}
	return b.String()
}
