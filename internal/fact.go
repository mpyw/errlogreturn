package internal

import (
	"fmt"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/mpyw/errlogreturn/internal/store"
)

// Fact carries a function's summary to the packages that import it.
type Fact struct {
	// FlowsTo[i] is a bit set of the results that parameter i may carry into.
	FlowsTo []uint64
	// Logs[i] reports that parameter i is logged on every path that returns.
	Logs []bool
	// Must[i] reports that the function assigns the whole of what parameter
	// i points to on every path that returns.
	Must []bool
	// FieldFlows lists the results made from memory below a parameter,
	// where the parameter itself does not flow.
	FieldFlows []FactFieldFlow
	// Sink reports that the function is declared with //errlogreturn:sink.
	Sink bool
	// Writes[i] lists the paths below parameter i that the function may
	// write. An empty path is everything parameter i points to.
	Writes [][][]int
}

// FactTable carries the facts of the functions of one package, as a fact of
// the package, or of the methods of one type, as a fact of the type.
//
// A driver copies every fact of a package to each package that depends on it,
// directly or not. With a fact per function, the x/tools checker held 7.5
// million of them for fleet-server, from 36 thousand functions (#83). Methods
// are not in the package's table, since under go vet a package fact reaches
// only the direct importers, and a method is called from further away.
type FactTable struct {
	// Entries is sorted by name.
	Entries []FactEntry
}

// FactEntry is the fact of one function or method.
type FactEntry struct {
	Name string
	Fact *Fact
}

// AFact marks FactTable as an analysis fact.
func (*FactTable) AFact() {}

// factBook holds the tables the pass exports.
//
//declscope:shared
type factBook struct {
	// factTables is keyed by the type of the methods, nil for functions.
	//
	//declscope:private
	factTables map[*types.TypeName]*FactTable
}

// factReceiver is the type that declares the method obj. It is nil for a
// function, and ok is false for an interface method, whose fact is its own: it
// is only ever a sink.
func factReceiver(obj *types.Func) (tn *types.TypeName, ok bool) {
	recv := obj.Signature().Recv()
	if recv == nil {
		return nil, true
	}
	t := types.Unalias(recv.Type())
	if p, ok := t.(*types.Pointer); ok {
		t = types.Unalias(p.Elem())
	}
	n, ok := t.(*types.Named)
	if !ok || types.IsInterface(n) {
		return nil, false
	}
	return n.Origin().Obj(), true
}

// factOf returns the fact about obj, or nil.
//
//declscope:shared
func (c *checker) factOf(obj *types.Func) *Fact {
	tn, ok := factReceiver(obj)
	if !ok {
		var f Fact
		if c.pass.ImportObjectFact(obj, &f) {
			return &f
		}
		return nil
	}
	// The table stays empty when there is no fact.
	var t FactTable
	if tn != nil {
		c.pass.ImportObjectFact(tn, &t)
	} else {
		c.pass.ImportPackageFact(obj.Pkg(), &t)
	}
	i, ok := slices.BinarySearchFunc(t.Entries, obj.Name(), func(e FactEntry, name string) int {
		return strings.Compare(e.Name, name)
	})
	if !ok {
		return nil
	}
	return t.Entries[i].Fact
}

// factAdd records the fact about obj, a function or a method that has a
// declaration of its own, for factExport.
//
//declscope:shared
func (c *checker) factAdd(obj *types.Func, f *Fact) {
	tn, _ := factReceiver(obj)
	if c.factTables == nil {
		c.factTables = make(map[*types.TypeName]*FactTable)
	}
	t := c.factTables[tn]
	if t == nil {
		t = new(FactTable)
		c.factTables[tn] = t
	}
	t.Entries = append(t.Entries, FactEntry{Name: obj.Name(), Fact: f})
}

// factExport publishes what factAdd recorded.
//
//declscope:shared
func (c *checker) factExport() {
	for tn, t := range c.factTables {
		slices.SortStableFunc(t.Entries, func(a, b FactEntry) int {
			return strings.Compare(a.Name, b.Name)
		})
		if tn == nil {
			c.pass.ExportPackageFact(t)
		} else {
			c.pass.ExportObjectFact(tn, t)
		}
	}
}

// factPath renders a written path: a field by its index, an element as [],
// and a loaded pointer as *. The empty path renders as nothing.
func factPath(p []int) string {
	var b strings.Builder
	for _, s := range p {
		switch s {
		case store.Elem:
			b.WriteString(".[]")
		case store.Any:
			b.WriteString(".**")
		case store.Deref:
			b.WriteString(".*")
		default:
			if i, ok := store.IsIndex(s); ok {
				b.WriteString(".[" + strconv.Itoa(i) + "]")
				continue
			}
			b.WriteString("." + strconv.Itoa(s))
		}
	}
	return b.String()
}

// FactFieldFlow is a result made from the memory at Path below input In.
type FactFieldFlow struct {
	In, Out int
	Path    []int
}

// AFact marks Fact as an analysis fact.
func (*Fact) AFact() {}

// String renders the fact the way the tests spell it: "carries p0→r1" for a
// parameter carried into a result, "logs p0" for a parameter always logged,
// "writes p0.1" for field 1 of what a parameter points to, which the
// function may write, "writes p0" for all of it,
// "sink" for a declared sink, and "carries nothing" for a summary published
// only to stop a caller from guessing.
func (f *Fact) String() string {
	var parts []string
	for i, b := range f.FlowsTo {
		for j := range 64 {
			if b&(1<<j) != 0 {
				parts = append(parts, fmt.Sprintf("carries p%d→r%d", i, j))
			}
		}
	}
	for _, ff := range f.FieldFlows {
		parts = append(parts, fmt.Sprintf("carries p%d%s→r%d", ff.In, factPath(ff.Path), ff.Out))
	}
	for i, l := range f.Logs {
		if l {
			parts = append(parts, fmt.Sprintf("logs p%d", i))
		}
	}
	for i, paths := range f.Writes {
		for _, p := range paths {
			parts = append(parts, "writes p"+strconv.Itoa(i)+factPath(p))
		}
	}
	if f.Sink {
		parts = append(parts, "sink")
	}
	if len(parts) == 0 {
		return "carries nothing"
	}
	return strings.Join(parts, ", ")
}

// meaningful reports whether a fact says anything a caller could use.
//
//declscope:shared
func (f *Fact) meaningful() bool {
	return slices.ContainsFunc(f.FlowsTo, func(b uint64) bool { return b != 0 }) ||
		slices.Contains(f.Logs, true) ||
		slices.ContainsFunc(f.Writes, func(w [][]int) bool { return len(w) > 0 }) ||
		len(f.FieldFlows) > 0
}
