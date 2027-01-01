// Package facttest runs the analyzer on fixtures that state its facts.
package facttest

import (
	"bytes"
	"encoding/gob"
	"go/types"
	"sync"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/errlogreturn/internal"
)

// Run runs a on the fixtures of dir, as analysistest does, and holds it to the
// facts they state.
func Run(t *testing.T, dir string, a *analysis.Analyzer, patterns ...string) {
	t.Helper()
	analysistest.Run(t, dir, perFunc(a), patterns...)
}

// perFunc returns a with its facts spread over the functions they are about.
// The analyzer exports a table per type and per package, which analysistest
// would want stated in one comment. The tables go through gob, as they do
// under go vet, and reach the importing packages through this map. A fact that
// gob fails on is missing there, so a fixture that reads it fails.
func perFunc(a *analysis.Analyzer) *analysis.Analyzer {
	type key struct {
		of    any // a types.Object or a *types.Package
		table bool
	}
	var mu sync.Mutex
	facts := make(map[key][]byte)
	isTable := func(f analysis.Fact) bool { _, ok := f.(*internal.FactTable); return ok }
	put := func(of any, f analysis.Fact) {
		var buf bytes.Buffer
		_ = gob.NewEncoder(&buf).Encode(f)
		mu.Lock()
		defer mu.Unlock()
		facts[key{of, isTable(f)}] = buf.Bytes()
	}
	get := func(of any, f analysis.Fact) bool {
		mu.Lock()
		defer mu.Unlock()
		return gob.NewDecoder(bytes.NewReader(facts[key{of, isTable(f)}])).Decode(f) == nil
	}

	spread := *a
	spread.FactTypes = []analysis.Fact{new(internal.Fact)}
	spread.Run = func(pass *analysis.Pass) (any, error) {
		p := *pass
		p.ImportObjectFact = func(o types.Object, f analysis.Fact) bool { return get(o, f) }
		p.ImportPackageFact = func(pkg *types.Package, f analysis.Fact) bool { return get(pkg, f) }
		p.ExportObjectFact = func(o types.Object, f analysis.Fact) {
			put(o, f)
			switch f := f.(type) {
			case *internal.Fact:
				pass.ExportObjectFact(o, f)
			case *internal.FactTable:
				for _, e := range f.Entries {
					m, _, _ := types.LookupFieldOrMethod(types.NewPointer(o.Type()), false, pass.Pkg, e.Name)
					pass.ExportObjectFact(m, e.Fact)
				}
			}
		}
		p.ExportPackageFact = func(f analysis.Fact) {
			put(pass.Pkg, f)
			for _, e := range f.(*internal.FactTable).Entries {
				// An init or a _ is not in the scope, and nothing calls it.
				if fn := pass.Pkg.Scope().Lookup(e.Name); fn != nil {
					pass.ExportObjectFact(fn, e.Fact)
				}
			}
		}
		return a.Run(&p)
	}
	return &spread
}
