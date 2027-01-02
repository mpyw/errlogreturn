//go:build leanmodel

package leanwalk

import (
	"encoding/json"
	"fmt"
	"go/constant"
	"go/types"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal"
	"github.com/mpyw/errlogreturn/internal/leanmodel"
)

// The test of `writes` (internal/summary.go, summaryWrites) against its Lean model,
// proof/ErrLogReturn/Writes.lean. Writers come in clusters that call each other. A writer
// stores into memory below its parameters, by fields, constant and other indexes and loaded
// pointers, through a φ-node, a local variable that holds a parameter, or a local struct, and
// stores pointers where the analysis loses them. The analyzer's summary is read off the fact it
// exports, and the model's off `WSys.stored`. The two must name the same paths for every
// parameter of every writer.

// writesDefaultWriters is how many writers a run generates when ELR_LEAN_WRITERS is not set.
const writesDefaultWriters = 3000

// writesHeader opens each generated package. c and i decide nothing the analyzer reads.
const writesHeader = `package gen

type T struct {
	err  error
	next *T
	arr  [3]error
	s    []error
}

var (
	sinkT   *T
	sinkAny any
	cnt     int
)

func c() bool { return cnt > 0 }

func i() int { return cnt }
`

// writesParam is a parameter of a writer: a *T, or an interface.
type writesParam struct {
	iface bool
}

// writesFunc is one generated writer.
type writesFunc struct {
	params []writesParam
}

// writesGen writes one package.
type writesGen struct {
	r *rand.Rand
	// cluster holds the parameters of each writer of the cluster being written, and base is
	// the number of its first writer in the package.
	cluster [][]writesParam
	base    int
	// params are the parameters of the writer being written, and vars counts the locals it has
	// named.
	params []writesParam
	vars   int
	// asserted is the local asserted with ok that the statement being written may use, or "".
	asserted string
	lines    []string
}

func (g *writesGen) pick(n int) bool { return g.r.IntN(100) < n }

func (g *writesGen) line(depth int, format string, args ...any) {
	g.lines = append(g.lines, strings.Repeat("\t", depth)+fmt.Sprintf(format, args...))
}

// ptr is an expression of type *T: a parameter, asserted when it is an interface, or the local
// asserted with ok, and some pointers loaded below it.
func (g *writesGen) ptr() string {
	k := g.r.IntN(len(g.params))
	e := fmt.Sprintf("p%d", k)
	if g.asserted != "" && g.pick(60) {
		e = g.asserted
	} else if g.params[k].iface {
		e += ".(*T)"
	}
	for g.pick(25) {
		e += ".next"
	}
	return e
}

// iface is an interface parameter, or "" when the writer has none.
func (g *writesGen) iface() string {
	var ks []int
	for k, p := range g.params {
		if p.iface {
			ks = append(ks, k)
		}
	}
	if len(ks) == 0 {
		return ""
	}
	return fmt.Sprintf("p%d", ks[g.r.IntN(len(ks))])
}

// write writes below the pointer x.
func (g *writesGen) write(depth int, x string) {
	switch g.r.IntN(10) {
	case 0, 1, 8:
		g.line(depth, "%s.err = nil", x)
	case 2:
		g.line(depth, "%s.next = nil", x)
	case 3:
		g.line(depth, "%s.arr[%d] = nil", x, g.r.IntN(3))
	case 4:
		g.line(depth, "%s.arr[i()] = nil", x)
	case 5:
		g.line(depth, "%s.s[%d] = nil", x, g.r.IntN(3))
	case 6:
		g.line(depth, "%s.s[i()] = nil", x)
	case 7:
		g.line(depth, "*%s = *%s", x, g.ptr())
	default:
		g.line(depth, "%s.next = %s", x, g.ptr())
	}
}

// stmt writes one statement, or a few that go together.
func (g *writesGen) stmt(depth int) {
	switch n := g.r.IntN(100); {
	case n < 38:
		g.write(depth, g.ptr())
	case n < 48:
		// An assertion with ok, and a statement that may use the pointer.
		e := g.iface()
		if e == "" {
			g.write(depth, g.ptr())
			return
		}
		v, outer := fmt.Sprintf("x%d", g.vars), g.asserted
		g.vars++
		g.line(depth, "if %s, ok := %s.(*T); ok {", v, e)
		g.line(depth+1, "_ = %s", v)
		g.asserted = v
		g.stmt(depth + 1)
		g.asserted = outer
		g.line(depth, "}")
	case n < 51:
		g.line(depth, "sinkT = %s", g.ptr())
	case n < 54:
		if e := g.iface(); e != "" && g.pick(50) {
			g.line(depth, "sinkAny = %s", e)
		} else {
			g.line(depth, "sinkAny = %s", g.ptr())
		}
	case n < 69:
		g.call(depth)
	case n < 78:
		// A φ-node of pointers.
		v := g.vars
		g.vars++
		g.line(depth, "x%d := %s", v, g.ptr())
		g.line(depth, "if c() {")
		g.line(depth+1, "x%d = %s", v, g.ptr())
		g.line(depth, "}")
		g.write(depth, fmt.Sprintf("x%d", v))
	case n < 88:
		// A local variable that holds a pointer, and a write through it.
		v := g.vars
		g.vars++
		g.line(depth, "x%d := %s", v, g.ptr())
		if g.pick(40) {
			g.line(depth, "if c() {")
			g.line(depth+1, "x%d = %s", v, g.ptr())
			g.line(depth, "}")
		}
		g.line(depth, "px%d := &x%d", v, v)
		g.write(depth, fmt.Sprintf("(*px%d)", v))
	case n < 95:
		// A local struct that holds a pointer, or an interface, and a write through it.
		v := g.vars
		g.vars++
		if e := g.iface(); e != "" && g.pick(50) {
			g.line(depth, "var s%d struct{ v any }", v)
			if g.pick(70) {
				g.line(depth, "s%d.v = %s", v, e)
			} else {
				g.line(depth, "s%d.v = %s", v, g.ptr())
			}
			g.write(depth, fmt.Sprintf("s%d.v.(*T)", v))
		} else {
			g.line(depth, "var s%d struct{ v *T }", v)
			g.line(depth, "s%d.v = %s", v, g.ptr())
			g.write(depth, fmt.Sprintf("s%d.v", v))
		}
	case n < 97:
		// More paths below one input than summaryMaxPaths keeps, none a prefix of another.
		x := g.ptr()
		paths := []string{".err", ".arr[0]", ".arr[1]", ".arr[2]", ".arr[i()]", ".s[0]", ".s[1]",
			".s[2]", ".s[i()]", ".next.err", ".next.arr[0]", ".next.s[i()]"}
		g.r.Shuffle(len(paths), func(a, b int) { paths[a], paths[b] = paths[b], paths[a] })
		for _, p := range paths[:9+g.r.IntN(4)] {
			g.line(depth, "%s%s = nil", x, p)
		}
	default:
		g.line(depth, "if c() {")
		g.stmt(depth + 1)
		g.line(depth, "}")
	}
}

// call calls a writer of the cluster, itself included, with arguments of its own.
func (g *writesGen) call(depth int) {
	h := g.r.IntN(len(g.cluster))
	var args []string
	for _, p := range g.cluster[h] {
		if e := g.iface(); p.iface && e != "" && g.pick(60) {
			args = append(args, e)
		} else {
			args = append(args, g.ptr())
		}
	}
	g.line(depth, "f%d(%s)", g.base+h, strings.Join(args, ", "))
}

// writesSource is a generated package and where each writer is in it.
type writesSource struct {
	text  string
	funcs []writesFunc
	// clusters holds the number of the first writer of each cluster, and its size.
	clusters [][2]int
}

// writesPackage generates a package of n writers.
func writesPackage(r *rand.Rand, n int) writesSource {
	g := &writesGen{r: r, lines: strings.Split(strings.TrimRight(writesHeader, "\n"), "\n")}
	var src writesSource
	for len(src.funcs) < n {
		size := min(n-len(src.funcs), []int{1, 1, 2, 2, 3, 4}[r.IntN(6)])
		g.base = len(src.funcs)
		g.cluster = make([][]writesParam, size)
		for h := range g.cluster {
			for range 1 + r.IntN(3) {
				g.cluster[h] = append(g.cluster[h], writesParam{iface: r.IntN(100) < 25})
			}
		}
		src.clusters = append(src.clusters, [2]int{g.base, size})
		for h := range size {
			g.params, g.vars = g.cluster[h], 0
			var ps []string
			for k, p := range g.params {
				t := "*T"
				if p.iface {
					t = "any"
				}
				ps = append(ps, fmt.Sprintf("p%d %s", k, t))
			}
			g.line(0, "")
			g.line(0, "func f%d(%s) {", g.base+h, strings.Join(ps, ", "))
			for range 1 + r.IntN(12) {
				g.stmt(1)
			}
			g.line(0, "}")
			src.funcs = append(src.funcs, writesFunc{params: g.params})
		}
	}
	src.text = strings.Join(g.lines, "\n") + "\n"
	return src
}

// writesKinds says which parts of the rule add a path to an input.
type writesKinds struct {
	Rooted    bool `json:"rooted"`
	Alias     bool `json:"alias"`
	Lose      bool `json:"lose"`
	Call      bool `json:"call"`
	Collapsed bool `json:"collapsed"`
}

// writesAnswerFunc is the model's answer for one writer.
type writesAnswerFunc struct {
	NoPhi   bool          `json:"noPhi"`
	AliasOk bool          `json:"aliasOk"`
	IfaceOk bool          `json:"ifaceOk"`
	Sound   bool          `json:"sound"`
	Writes  [][][]int     `json:"writes"`
	Kinds   []writesKinds `json:"kinds"`
}

// writesAnswer is the model's answer for one cluster.
type writesAnswer struct {
	WellFormed bool               `json:"wellFormed"`
	Why        string             `json:"why"`
	Fix        bool               `json:"fix"`
	Funcs      []writesAnswerFunc `json:"funcs"`
}

// writesWriter is one writer with what the analyzer and the model say of it.
type writesWriter struct {
	name, source string
	body         []map[string]any
	inputs       []int
	ifaces       []bool
	// assertsOk reports that it asserts a pointer with ok.
	assertsOk bool
	// callees are the writers it calls, by number in the package.
	callees  []int
	number   int
	analyzer [][][]int
	model    writesAnswerFunc
}

// writesCluster is a cluster of writers, which the model gets as one system.
type writesCluster struct {
	writers []*writesWriter
	answer  writesAnswer
}

// TestWritesAgreesWithLean holds the analyzer's `writes` to the Lean model of it. For each writer
// the paths the analyzer's fact lists below each parameter must be the paths `WSys.stored` lists,
// as sets. ELR_LEAN_SEED picks the programs, and ELR_LEAN_WRITERS says how many writers there are.
// A run of fewer writers than the default has its floors scaled down with it.
func TestWritesAgreesWithLean(t *testing.T) {
	seed := leanEnvInt(t, "ELR_LEAN_SEED", 1)
	total := leanEnvInt(t, "ELR_LEAN_WRITERS", writesDefaultWriters)
	packages := (total + leanPackageSize - 1) / leanPackageSize
	start := time.Now()

	var sources []writesSource
	texts := make([]string, packages)
	for p := range packages {
		r := rand.New(rand.NewPCG(uint64(seed), uint64(p)+2<<32))
		sources = append(sources, writesPackage(r, min(leanPackageSize, total-p*leanPackageSize)))
		texts[p] = sources[p].text
	}
	var clusters []*writesCluster
	for p, res := range leanAnalyze(t, texts) {
		clusters = append(clusters, writesExtract(t, p, sources[p], res)...)
	}
	writesAsk(t, clusters)

	failed, writers := 0, 0
	floors := floorCounts{}
	for _, c := range clusters {
		floors.addWrites(c)
		for _, w := range c.writers {
			writers++
			if msg := writesCompare(w); msg != "" {
				failed++
				if failed <= 5 {
					t.Errorf("%s: %s\n%s", w.name, msg, writesDescribe(c))
				}
			}
		}
	}
	if failed > 0 {
		t.Errorf("the analyzer and the model disagree on %d of %d writers", failed, writers)
	}
	floors.checkWrites(t, writers, writesDefaultWriters)
	t.Logf("%d writers in %d clusters, %d disagreements, %v", writers, len(clusters), failed, time.Since(start).Round(time.Millisecond))
}

// writesAsk asks the model about each cluster, and fails the test for an answer it cannot use.
func writesAsk(t *testing.T, clusters []*writesCluster) {
	t.Helper()
	requests := make([]map[string]any, len(clusters))
	for i, c := range clusters {
		funcs := make([]map[string]any, len(c.writers))
		for j, w := range c.writers {
			funcs[j] = map[string]any{"body": w.body, "inputs": w.inputs, "ifaces": w.ifaces}
		}
		requests[i] = map[string]any{"fn": "writes", "funcs": funcs}
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		c := clusters[i]
		if err := json.Unmarshal(raw, &c.answer); err != nil {
			t.Fatalf("%s: the model's answer %s: %v", c.writers[0].name, raw, err)
		}
		if !c.answer.WellFormed {
			t.Fatalf("%s: the model finds the extracted cluster malformed: %s\n%s", c.writers[0].name, c.answer.Why, writesDescribe(c))
		}
		if len(c.answer.Funcs) != len(c.writers) {
			t.Fatalf("%s: the model answered for %d of %d writers", c.writers[0].name, len(c.answer.Funcs), len(c.writers))
		}
		for j, w := range c.writers {
			w.model = c.answer.Funcs[j]
			if len(w.model.Writes) != len(w.inputs) || len(w.model.Kinds) != len(w.inputs) {
				t.Fatalf("%s: the model answered for %d of %d inputs", w.name, len(w.model.Writes), len(w.inputs))
			}
		}
	}
}

// writesExtract extracts every writer of one analyzed package, with the paths the analyzer's
// fact lists for it.
func writesExtract(t *testing.T, p int, src writesSource, res *analysistest.Result) []*writesCluster {
	t.Helper()
	// errlogreturn builds its SSA in Run and keeps none of it, so build the
	// same SSA again from the pass it analyzed.
	result, err := buildssa.Analyzer.Run(res.Pass)
	if err != nil {
		t.Fatal(err)
	}
	info := result.(*buildssa.SSA)
	byName := make(map[string]*ssa.Function)
	for _, fn := range info.SrcFuncs {
		byName[fn.Name()] = fn
	}
	facts := make(map[string]*internal.Fact)
	// The writers are functions, so their facts are in the package's table.
	for _, f := range res.Facts[nil] {
		for _, e := range f.(*internal.FactTable).Entries {
			facts[e.Name] = e.Fact
		}
	}
	var out []*writesCluster
	for _, cl := range src.clusters {
		c := &writesCluster{}
		for n := cl[0]; n < cl[0]+cl[1]; n++ {
			name := fmt.Sprintf("f%d", n)
			fn := byName[name]
			if fn == nil {
				t.Fatalf("gen%d: no SSA for %s", p, name)
			}
			w := &writesWriter{name: fmt.Sprintf("gen%d.%s", p, name), number: n, source: writesSourceOf(src.text, name)}
			if err := writesExtractFunc(w, fn, cl[0], cl[1]); err != nil {
				t.Fatalf("%s: %v\n%s", w.name, err, w.source)
			}
			w.analyzer = make([][][]int, len(w.inputs))
			if f := facts[name]; f != nil {
				copy(w.analyzer, f.Writes)
			}
			c.writers = append(c.writers, w)
		}
		out = append(out, c)
	}
	return out
}

// writesSourceOf is the text of the function name in text, for a failure's message.
func writesSourceOf(text, name string) string {
	start := strings.Index(text, "\nfunc "+name+"(")
	if start < 0 {
		return ""
	}
	end := strings.Index(text[start+1:], "\n}")
	if end < 0 {
		return text[start+1:]
	}
	return text[start+1 : start+1+end+2]
}

// writesExtractFunc reads fn as the model's writer: every instruction that summaryWrites reads,
// in block order. A cluster's writers are numbered from 0 in the model's system.
func writesExtractFunc(w *writesWriter, fn *ssa.Function, base, size int) error {
	ids := make(map[ssa.Value]int)
	next := 1
	var fail error
	failf := func(format string, args ...any) {
		if fail == nil {
			fail = fmt.Errorf(format, args...)
		}
	}
	// id names a value. An interface made from a pointer is the pointer, as typeutil.Unbox
	// reads it, and a package-level variable is defined where it is first named.
	var id func(v ssa.Value) int
	id = func(v ssa.Value) int {
		if mi, ok := v.(*ssa.MakeInterface); ok {
			return id(mi.X)
		}
		if n, ok := ids[v]; ok {
			return n
		}
		ids[v] = next
		next++
		switch v := v.(type) {
		case *ssa.Global:
			w.body = append(w.body, map[string]any{"op": "global", "x": ids[v]})
		case *ssa.Const:
			failf("the constant %s is used as a pointer", v)
		}
		return ids[v]
	}
	for _, p := range fn.Params {
		w.inputs = append(w.inputs, id(p))
		_, iface := p.Type().Underlying().(*types.Interface)
		w.ifaces = append(w.ifaces, iface)
	}
	// stored is the value a store writes, or nil for one that is not a pointer.
	stored := func(v ssa.Value) any {
		if _, ok := v.(*ssa.Const); ok {
			return nil
		}
		switch v.Type().Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
			return id(v)
		}
		return nil
	}
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Alloc:
				w.body = append(w.body, map[string]any{"op": "alloc", "x": id(in)})
			case *ssa.FieldAddr:
				w.body = append(w.body, map[string]any{"op": "field", "x": id(in), "a": id(in.X), "f": in.Field})
			case *ssa.IndexAddr:
				var k any
				if c, ok := in.Index.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Int {
					n, _ := constant.Int64Val(c.Value)
					k = n
				}
				w.body = append(w.body, map[string]any{"op": "index", "x": id(in), "a": id(in.X), "k": k})
			case *ssa.UnOp:
				if in.Op.String() != "*" {
					failf("unexpected %s", in)
					continue
				}
				w.body = append(w.body, map[string]any{"op": "load", "x": id(in), "a": id(in.X)})
			case *ssa.TypeAssert:
				// With ok, the pointer is an Extract of the tuple.
				if !in.CommaOk {
					w.body = append(w.body, map[string]any{"op": "cast", "x": id(in), "a": id(in.X)})
				}
			case *ssa.Extract:
				ta, ok := in.Tuple.(*ssa.TypeAssert)
				if !ok {
					failf("unexpected %s", in)
					continue
				}
				// Locate stops here and add goes on, as at a φ-node with one edge.
				if in.Index == 0 {
					w.assertsOk = true
					w.body = append(w.body, map[string]any{"op": "phi", "x": id(in), "ops": []int{id(ta.X)}})
				}
			case *ssa.Phi:
				var ops []int
				for _, e := range in.Edges {
					ops = append(ops, id(e))
				}
				w.body = append(w.body, map[string]any{"op": "phi", "x": id(in), "ops": ops})
			case *ssa.Store:
				w.body = append(w.body, map[string]any{"op": "store", "a": id(in.Addr), "v": stored(in.Val)})
			case *ssa.Call:
				callee := in.Call.StaticCallee()
				if callee == nil {
					failf("a call with no static callee: %s", in)
					continue
				}
				var h int
				if _, err := fmt.Sscanf(callee.Name(), "f%d", &h); err != nil || h < base || h >= base+size {
					if len(in.Call.Args) > 0 {
						failf("a call of %s with arguments", callee.Name())
					}
					continue
				}
				args := make([]int, len(in.Call.Args))
				for k, a := range in.Call.Args {
					args[k] = id(a)
				}
				w.callees = append(w.callees, h)
				w.body = append(w.body, map[string]any{"op": "call", "h": h - base, "args": args})
			case *ssa.MakeInterface, *ssa.If, *ssa.Jump, *ssa.Return, *ssa.DebugRef:
			default:
				failf("unexpected %T: %s", in, in)
			}
		}
	}
	return fail
}

// writesSet renders the paths as a sorted list of strings, for comparing two lists as sets.
func writesSet(paths [][]int) []string {
	out := make([]string, 0, len(paths))
	for _, p := range paths {
		out = append(out, fmt.Sprint(p))
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// writesCompare returns what is wrong when the analyzer's writes and the model's differ, or the
// empty string.
func writesCompare(w *writesWriter) string {
	var wrong []string
	for k := range w.inputs {
		got, want := writesSet(w.analyzer[k]), writesSet(w.model.Writes[k])
		if !slices.Equal(got, want) {
			wrong = append(wrong, fmt.Sprintf("input %d: the analyzer writes %v, the model %v", k, got, want))
		}
	}
	return strings.Join(wrong, "; ")
}

// writesDescribe prints each writer of c: its source, the model's writer, and both answers.
func writesDescribe(c *writesCluster) string {
	var b strings.Builder
	for _, w := range c.writers {
		body, _ := json.Marshal(w.body)
		fmt.Fprintf(&b, "source of %s:\n%s\nbody: %s\ninputs: %v, ifaces: %v\nanalyzer: %v\nmodel: %v\n", w.name, w.source, body, w.inputs, w.ifaces, w.analyzer, w.model.Writes)
	}
	fmt.Fprintf(&b, "stored table closed: %v\n", c.answer.Fix)
	return b.String()
}

// writesFloorMins are the least number of inputs, writers or clusters of each shape that a run of
// writesDefaultWriters must have, counted from the model's answers, so that a shape the generator
// never writes fails the test instead of passing it by not being tried.
var writesFloorMins = map[string]int{
	// Both answers, and the shape of the paths.
	"inputs written":                                                2700,
	"inputs not written":                                            300,
	"interface inputs written":                                      650,
	"inputs with a path to a field":                                 800,
	"inputs with a path through a loaded pointer":                   500,
	"inputs with a path to an element at a constant index":          250,
	"inputs with a path to an element at an unknown index":          240,
	"inputs written everywhere (the empty path)":                    1800,
	"inputs with more than one path (summaryAddPath keeps several)": 380,
	// Each part of the rule adds a path, and summaryMaxPaths is reached.
	"inputs written by a store rooted at them":          2100,
	"inputs written through a variable that holds them": 500,
	"inputs written by a store of them (lose)":          1400,
	"inputs written by a call":                          1400,
	"inputs written everywhere past summaryMaxPaths":    50,
	// Calls, and the order the analyzer meets the writers in.
	"writers that call themselves":     500,
	"writers that call another writer": 550,
	// Where the proof applies, and the worlds where the analyzer misses a write (#68).
	"clusters whose stored table is closed":                                600,
	"writers that stored_sound covers":                                     600,
	"clusters whose stored table is not closed (iface_miss)":               25,
	"writers with a φ-node of pointers, and no assertion with ok":          700,
	"writers with a pointer asserted with ok":                              280,
	"writers with a variable stored two values (alias_miss, cursor_miss)":  190,
	"writers with an interface stored in a local struct (ifaceStore_miss)": 100,
}

// addWrites counts the shapes of one cluster.
func (f floorCounts) addWrites(c *writesCluster) {
	if c.answer.Fix {
		f["clusters whose stored table is closed"]++
	} else {
		f["clusters whose stored table is not closed (iface_miss)"]++
	}
	for _, w := range c.writers {
		if !w.model.NoPhi && !w.assertsOk {
			f["writers with a φ-node of pointers, and no assertion with ok"]++
		}
		if w.assertsOk {
			f["writers with a pointer asserted with ok"]++
		}
		if !w.model.AliasOk {
			f["writers with a variable stored two values (alias_miss, cursor_miss)"]++
		}
		if !w.model.IfaceOk {
			f["writers with an interface stored in a local struct (ifaceStore_miss)"]++
		}
		if w.model.Sound && c.answer.Fix {
			f["writers that stored_sound covers"]++
		}
		if slices.Contains(w.callees, w.number) {
			f["writers that call themselves"]++
		}
		if slices.ContainsFunc(w.callees, func(h int) bool { return h != w.number }) {
			f["writers that call another writer"]++
		}
		for k, paths := range w.model.Writes {
			kinds := w.model.Kinds[k]
			if len(paths) > 0 {
				f["inputs written"]++
			} else {
				f["inputs not written"]++
			}
			if w.ifaces[k] && len(paths) > 0 {
				f["interface inputs written"]++
			}
			for name, ok := range map[string]bool{
				"inputs written by a store rooted at them":                      kinds.Rooted,
				"inputs written through a variable that holds them":             kinds.Alias,
				"inputs written by a store of them (lose)":                      kinds.Lose,
				"inputs written by a call":                                      kinds.Call,
				"inputs written everywhere past summaryMaxPaths":                kinds.Collapsed,
				"inputs with a path through a loaded pointer":                   writesHasStep(paths, func(s int) bool { return s == -2 }),
				"inputs with a path to an element at an unknown index":          writesHasStep(paths, func(s int) bool { return s == -1 }),
				"inputs with a path to an element at a constant index":          writesHasStep(paths, func(s int) bool { return s <= -3 }),
				"inputs with a path to a field":                                 writesHasStep(paths, func(s int) bool { return s >= 0 }),
				"inputs written everywhere (the empty path)":                    slices.ContainsFunc(paths, func(p []int) bool { return len(p) == 0 }),
				"inputs with more than one path (summaryAddPath keeps several)": len(paths) > 1,
			} {
				if ok {
					f[name]++
				}
			}
		}
	}
}

// writesHasStep reports whether some path has a step that ok holds of.
func writesHasStep(paths [][]int, ok func(int) bool) bool {
	return slices.ContainsFunc(paths, func(p []int) bool { return slices.ContainsFunc(p, ok) })
}

// checkWrites fails the test for each shape under its floor, scaled to the number of writers the
// run had. It logs every count.
func (f floorCounts) checkWrites(t *testing.T, writers, forWriters int) {
	t.Helper()
	for _, name := range slices.Sorted(maps.Keys(writesFloorMins)) {
		want := max(1, writesFloorMins[name]*writers/forWriters)
		t.Logf("floor: %s: %d (at least %d)", name, f[name], want)
		if f[name] < want {
			t.Errorf("%s: %d, want at least %d: the generator does not write this shape often enough", name, f[name], want)
		}
	}
}
