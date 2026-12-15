//go:build leanmodel

package leanwalk

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn"
	"github.com/mpyw/errlogreturn/internal/leanmodel"
)

// leanPackageSize is how many functions one generated package holds. The
// analyzer and the model each take them in one run.
//
//declscope:shared // summary_lean_test.go packs its helpers the same way
const leanPackageSize = 100

// leanDefaultPrograms is how many programs a run generates when
// ELR_LEAN_PROGRAMS is not set.
const leanDefaultPrograms = 4000

// leanAnswer is the model's answer to a walk request.
type leanAnswer struct {
	WellFormed bool         `json:"wellFormed"`
	Why        string       `json:"why"`
	Scc        bool         `json:"scc"`
	Reports    []leanReport `json:"reports"`
	Genuine    [][2]int     `json:"genuine"`
	Expand     [][2]int     `json:"expand"`
	Naive      [][2]int     `json:"naive"`
	NoExits    [][2]int     `json:"noExits"`
	Dropped    [][2]int     `json:"dropped"`
	// WithinBudget says no walk of the program is past the analyzer's step
	// budget. The model does not walk a program that is.
	WithinBudget bool `json:"withinBudget"`
}

// leanReport is one log call the analyzer must report.
//
//declscope:shared // floor_test.go follows the walk of each
type leanReport struct {
	Site      [2]int `json:"site"`
	Logged    int    `json:"logged"`
	Ret       int    `json:"ret"`
	Steps     []int  `json:"steps"`
	Chain     []int  `json:"chain"`
	Arities   []int  `json:"arities"`
	LoggedPhi bool   `json:"loggedPhi"`
}

// leanRecorder keeps what analysistest says went wrong instead of failing the
// test. A generated package has no want comments, so every report is
// unexpected to analysistest. The test reads the reports itself.
type leanRecorder struct {
	failures []string
}

func (r *leanRecorder) Errorf(format string, args ...any) {
	if !strings.Contains(format, "unexpected") {
		r.failures = append(r.failures, fmt.Sprintf(format, args...))
	}
}

// leanEnvInt reads a non-negative number from the environment.
//
//declscope:shared // summary_lean_test.go reads its own variables with it
func leanEnvInt(t *testing.T, name string, fallback int) int {
	t.Helper()
	v := os.Getenv(name)
	if v == "" {
		return fallback
	}
	n, err := strconv.Atoi(v)
	if err != nil || n < 0 {
		t.Fatalf("%s is %q, want a number", name, v)
	}
	return n
}

// leanProgram is one generated function with everything known about it.
//
//declscope:shared // floor_test.go counts the shapes of each
type leanProgram struct {
	// pkg and index say which generated package and function it is, and name
	// is how a failure calls it.
	//
	//declscope:private
	pkg, index int
	//declscope:private
	name string
	// source is the text of the function.
	source string
	ex     extracted
	answer leanAnswer
	// reported maps each line the analyzer reported to the line it said the
	// return is on.
	//
	//declscope:private
	reported map[int]int
	// skipped says why the program is not compared, or is empty. The model
	// does not claim the analyzer's answer for it.
	skipped leanSkip
}

// leanSkip is why a generated program is not held to the model.
type leanSkip string

//declscope:shared // floor_test.go limits how many programs are left out
const (
	// leanSkipScc is a program with a φ-node that reads a φ-node of a block on
	// a cycle with its own, such as `prev, cur = cur, mk()` in a loop. The
	// analyzer resolves both φ-nodes by one edge and reports what no run does
	// (`swap_unsound` in proof/ErrLogReturn/Fresh.lean), so the model, which
	// is proved sound, does not follow it.
	leanSkipScc leanSkip = "a φ-node reads a φ-node of its own cycle"
	// leanSkipBudget is a program whose walk of some log call would enter more
	// blocks than the analyzer's step budget (checkMaxSteps). Past it the analyzer
	// gives the walk up, and the model does not (`reportsWithin_eq`).
	leanSkipBudget leanSkip = "a walk past the analyzer's step budget"
)

// TestAnalyzerAgreesWithLean holds the analyzer's path walk to the Lean model
// of it. Random functions are rendered as Go source, the analyzer runs on the
// source, and the model runs on the SSA that Go built for each function. For
// every function the log calls the analyzer reports must be the ones the
// model reports, exactly.
//
// ELR_LEAN_SEED picks the programs, and ELR_LEAN_PROGRAMS says how many. A
// run of fewer programs than the default has its floors scaled down with it.
// The subtest MatchesRuns then runs the programs, and holds the reports of both
// to the runs (oracleWalk).
func TestAnalyzerAgreesWithLean(t *testing.T) {
	seed := leanEnvInt(t, "ELR_LEAN_SEED", 1)
	total := leanEnvInt(t, "ELR_LEAN_PROGRAMS", leanDefaultPrograms)
	packages := (total + leanPackageSize - 1) / leanPackageSize
	start := time.Now()

	var sources []genSource
	for p := range packages {
		r := rand.New(rand.NewPCG(uint64(seed), uint64(p)))
		sources = append(sources, genPackage(r, min(leanPackageSize, total-p*leanPackageSize)))
	}
	programs := leanRun(t, sources)

	failed := 0
	floors := floorCounts{}
	for _, p := range programs {
		floors.add(p)
		if p.skipped != "" {
			continue
		}
		if msg := leanCompare(p); msg != "" {
			failed++
			if failed <= 5 {
				t.Errorf("%s: %s\n%s", p.name, msg, leanDescribe(p))
			}
		}
	}
	if failed > 0 {
		t.Errorf("the analyzer and the model disagree on %d of %d programs", failed, len(programs))
	}
	floors.check(t, len(programs), leanDefaultPrograms)
	t.Logf("%d programs, %d disagreements, %v", len(programs), failed, time.Since(start).Round(time.Millisecond))
	t.Run("MatchesRuns", func(t *testing.T) { oracleWalk(t, sources, programs) })
}

// leanAnalyze writes each source text as a package of its own, runs the analyzer on all of
// them, and returns the results by the index of the text. It fails the test for anything that is
// not a disagreement: a package that does not compile, or that the analyzer fails on.
//
//declscope:shared // summary_lean_test.go analyzes its helpers with it
func leanAnalyze(t *testing.T, texts []string) []*analysistest.Result {
	t.Helper()
	dir := t.TempDir()
	var patterns []string
	for p, text := range texts {
		pattern := fmt.Sprintf("gen%d", p)
		file := filepath.Join(dir, "src", pattern, "gen.go")
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
		patterns = append(patterns, pattern)
	}

	rec := &leanRecorder{}
	results := analysistest.Run(rec, dir, errlogreturn.Analyzer, patterns...)
	if len(rec.failures) > 0 {
		t.Fatalf("analysistest failed:\n%s", strings.Join(rec.failures, "\n"))
	}
	if len(results) != len(texts) {
		t.Fatalf("analysistest returned %d of %d packages", len(results), len(texts))
	}
	out := make([]*analysistest.Result, len(texts))
	for _, res := range results {
		if res.Err != nil {
			t.Fatalf("the analyzer failed: %v", res.Err)
		}
		pkg := res.Action.Package
		p, err := strconv.Atoi(strings.TrimPrefix(pkg.PkgPath, "gen"))
		if err != nil || p >= len(texts) || out[p] != nil {
			t.Fatalf("analysistest returned the package %q", pkg.PkgPath)
		}
		if len(pkg.Errors) > 0 {
			t.Fatalf("package %s has errors: %v\n%s", pkg.PkgPath, pkg.Errors, texts[p])
		}
		out[p] = res
	}
	return out
}

// leanRun runs the analyzer on each package of sources, extracts every
// function from the SSA the analyzer was given, and asks the model about each.
// It fails the test for anything that is not a disagreement: a package that
// does not compile, a function the extractor cannot read, a program the model
// finds malformed.
func leanRun(t *testing.T, sources []genSource) []*leanProgram {
	t.Helper()
	texts := make([]string, len(sources))
	for p, src := range sources {
		texts[p] = src.text
	}
	results := leanAnalyze(t, texts)

	var programs []*leanProgram
	for p, res := range results {
		programs = append(programs, leanExtractAll(t, p, sources[p], res)...)
	}
	slices.SortFunc(programs, func(a, b *leanProgram) int {
		if a.pkg != b.pkg {
			return a.pkg - b.pkg
		}
		return a.index - b.index
	})

	requests := make([]map[string]any, len(programs))
	for i, p := range programs {
		requests[i] = map[string]any{"fn": "walk", "prog": p.ex.prog}
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		p := programs[i]
		if err := json.Unmarshal(raw, &p.answer); err != nil {
			t.Fatalf("%s: the model's answer %s: %v", p.name, raw, err)
		}
		if !p.answer.WellFormed {
			if p.answer.Scc {
				p.skipped = leanSkipScc
				continue
			}
			t.Fatalf("%s: the model finds the extracted program malformed: %s\n%s", p.name, p.answer.Why, leanDescribe(p))
		}
		if !p.answer.WithinBudget {
			p.skipped = leanSkipBudget
			continue
		}
		// The model's site and the extractor's must name the same log call.
		for _, r := range p.answer.Reports {
			if got := p.ex.logArg[extractSite{r.Site[0], r.Site[1]}]; got != r.Logged {
				t.Fatalf("%s: the model says the log call at %v logs value %d, the extractor says %d\n%s", p.name, r.Site, r.Logged, got, leanDescribe(p))
			}
		}
	}
	return programs
}

// leanExtractAll extracts every generated function of one analyzed package,
// and reads the analyzer's reports onto them.
func leanExtractAll(t *testing.T, p int, src genSource, res *analysistest.Result) []*leanProgram {
	t.Helper()
	info, ok := res.Pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	if !ok {
		t.Fatal("the pass has no SSA")
	}
	byName := make(map[string]*ssa.Function)
	for _, fn := range info.SrcFuncs {
		byName[fn.Name()] = fn
	}
	lines := strings.Split(src.text, "\n")
	var out []*leanProgram
	for i := range src.funcs {
		name := fmt.Sprintf("f%d", i)
		fn := byName[name]
		if fn == nil {
			t.Fatalf("gen%d: no SSA for %s", p, name)
		}
		ex, err := extractFunc(res.Pass.Fset, fn)
		text := strings.Join(lines[src.first[i]-1:src.last[i]], "\n")
		if err != nil {
			t.Fatalf("gen%d: %v\n%s", p, err, text)
		}
		out = append(out, &leanProgram{
			pkg: p, index: i, name: fmt.Sprintf("gen%d.%s", p, name),
			source: text, ex: ex, reported: make(map[int]int),
		})
	}
	for _, d := range res.Diagnostics {
		line := res.Pass.Fset.Position(d.Pos).Line
		i := slices.IndexFunc(out, func(q *leanProgram) bool {
			return src.first[q.index] <= line && line <= src.last[q.index]
		})
		if i < 0 {
			t.Fatalf("gen%d: a diagnostic outside every function, at line %d: %s", p, line, d.Message)
		}
		ret := 0
		if len(d.Related) == 1 {
			ret = res.Pass.Fset.Position(d.Related[0].Pos).Line
		}
		out[i].reported[line] = ret
	}
	return out
}

// leanModelLines are the source lines of the log calls the model reports, and
// the line of the return of each.
func leanModelLines(p *leanProgram) map[int]int {
	out := make(map[int]int)
	for _, r := range p.answer.Reports {
		out[p.ex.logLine[extractSite{r.Site[0], r.Site[1]}]] = p.ex.retLine[r.Ret]
	}
	return out
}

// leanCompare returns what is wrong when the analyzer reports other log calls
// than the model does, or the empty string.
func leanCompare(p *leanProgram) string {
	want := leanModelLines(p)
	var missing, extra []int
	for line := range want {
		if _, ok := p.reported[line]; !ok {
			missing = append(missing, line)
		}
	}
	for line := range p.reported {
		if _, ok := want[line]; !ok {
			extra = append(extra, line)
		}
	}
	slices.Sort(missing)
	slices.Sort(extra)
	if len(missing) > 0 || len(extra) > 0 {
		return fmt.Sprintf("the model reports the log calls at lines %v, which the analyzer misses, and the analyzer reports those at lines %v, which the model does not", missing, extra)
	}
	for line, ret := range want {
		if p.reported[line] != ret {
			return fmt.Sprintf("the log call at line %d returns at line %d in the model and at line %d in the analyzer", line, ret, p.reported[line])
		}
	}
	return ""
}

// leanDescribe prints a program, the model's program for it, and both
// answers.
func leanDescribe(p *leanProgram) string {
	prog, _ := json.Marshal(p.ex.prog)
	want := leanModelLines(p)
	var b strings.Builder
	fmt.Fprintf(&b, "source:\n%s\n", p.source)
	fmt.Fprintf(&b, "program: %s\n", prog)
	fmt.Fprintf(&b, "analyzer reports (log line: return line): %v\n", p.reported)
	fmt.Fprintf(&b, "model reports (log line: return line): %v\n", want)
	reports, _ := json.Marshal(p.answer.Reports)
	fmt.Fprintf(&b, "model reports: %s\n", reports)
	fmt.Fprintf(&b, "model genuine: %v, expand: %v, naive: %v, no exits: %v, dropped: %v\n", p.answer.Genuine, p.answer.Expand, p.answer.Naive, p.answer.NoExits, p.answer.Dropped)
	fmt.Fprintf(&b, "log lines: %v, return lines: %v\n", p.ex.logLine, p.ex.retLine)
	return b.String()
}
