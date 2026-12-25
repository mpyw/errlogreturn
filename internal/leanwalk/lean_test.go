//go:build leanmodel

package leanwalk

import (
	"encoding/json"
	"fmt"
	"maps"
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
//declscope:shared // summary_test.go packs its helpers the same way
const leanPackageSize = 100

// leanDefaultPrograms is how many programs a run generates when
// ELR_LEAN_PROGRAMS is not set.
const leanDefaultPrograms = 4000

// leanAnswer is the model's answer to a walk request.
type leanAnswer struct {
	WellFormed bool         `json:"wellFormed"`
	Why        string       `json:"why"`
	Reports    []leanReport `json:"reports"`
	Genuine    [][2]int     `json:"genuine"`
	Expand     [][2]int     `json:"expand"`
	ByRef      [][2]int     `json:"byRef"`
	PhiCycle   bool         `json:"phiCycle"`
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
//declscope:shared // summary_test.go reads its own variables with it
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

// leanSkipBudget is a program whose walk of some log call would enter more
// blocks than the analyzer's step budget (checkMaxSteps). Past it the analyzer
// gives the walk up, and the model does not (`reportsWithin_eq`).
//
//declscope:shared // floor_test.go limits how many programs are left out
const leanSkipBudget leanSkip = "a walk past the analyzer's step budget"

// TestAnalyzerAgreesWithLean holds the analyzer's path walk to the Lean model
// of it. Random functions are rendered as Go source, the analyzer runs on the
// source, and the model runs on the SSA that Go built for each function. For
// every function the log calls the analyzer reports must be the ones the
// model reports, exactly.
//
// ELR_LEAN_SEED picks the programs, and ELR_LEAN_PROGRAMS says how many. A
// run of fewer programs than the default has its floors scaled down with it.
// The subtest MatchesRuns then runs the programs, and holds the reports of both
// to the runs (leanOracle).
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
	t.Run("MatchesRuns", func(t *testing.T) { leanOracle(t, sources, programs) })
}

// TestAnalyzerAgreesWithLeanNoStep runs both sides on loops whose step never runs (gen21.f17 of
// seed 1). Such a loop has no counter φ-node, so its test reads the parameter the counter
// starts from, and the model must read that comparison as the analyzer does. In f0 the else
// needs s0 < 4 and s0 > 3, so neither side reports its log call. In f1 s0 == 3 reaches it.
func TestAnalyzerAgreesWithLeanNoStep(t *testing.T) {
	funcs := []string{`func f0(s0 int) error {
	v0 := mk()
	for i0 := s0; i0 < 4; i0-- {
		if i0 <= 3 {
			return nil
		} else {
			sink(v0)
			return v0
		}
	}
	return v0
}`, `func f1(s0 int) error {
	v0 := mk()
	for i0 := s0; i0 < 4; i0-- {
		if i0 <= 2 {
			return nil
		} else {
			sink(v0)
			return v0
		}
	}
	return v0
}`}
	programs := leanRun(t, []genSource{leanSource(funcs)})
	for _, p := range programs {
		if msg := leanCompare(p); msg != "" {
			t.Errorf("%s: %s\n%s", p.name, msg, leanDescribe(p))
		}
	}
	if got := len(programs[1].reported); got != 1 {
		t.Errorf("gen0.f1: the analyzer reports %d log calls, want 1", got)
	}
}

// leanSource is a package of hand-written functions, named f0, f1 and so on.
func leanSource(funcs []string) genSource {
	src := genSource{text: genHeader}
	for _, f := range funcs {
		src.text += "\n"
		src.first = append(src.first, strings.Count(src.text, "\n")+1)
		src.text += f + "\n"
		src.last = append(src.last, strings.Count(src.text, "\n"))
	}
	return src
}

// TestRetryLoopMatchesRuns checks the loop-exit rule on every retry loop of a table: the bound, and
// the guard of the log call. The walk may take the loop's exit after the log only when the guard
// lets the last attempt log. So the analyzer reports exactly then, the model reports what the
// analyzer does, and the runs log an error and return it exactly then too. The budget of c() calls
// covers every attempt, so the runs are all the runs there are.
func TestRetryLoopMatchesRuns(t *testing.T) {
	const maxBound, maxGuard = 8, 9
	ops := []struct {
		text  string
		holds func(n, k int) bool
	}{
		{"==", func(n, k int) bool { return n == k }},
		{"!=", func(n, k int) bool { return n != k }},
		{"<", func(n, k int) bool { return n < k }},
		{"<=", func(n, k int) bool { return n <= k }},
		{">", func(n, k int) bool { return n > k }},
		{">=", func(n, k int) bool { return n >= k }},
	}
	var funcs []string
	var want []bool
	for bound := 1; bound <= maxBound; bound++ {
		for _, op := range ops {
			for k := 0; k <= maxGuard; k++ {
				funcs = append(funcs, fmt.Sprintf(`func f%d() error {
	v0 := mk()
	for i0 := 1; i0 <= %d; i0++ {
		v0 = mk()
		if c() {
			return nil
		}
		if i0 %s %d {
			sink(v0)
		}
	}
	return v0
}`, len(funcs), bound, op.text, k))
				want = append(want, op.holds(bound, k))
			}
		}
	}
	src := leanSource(funcs)
	programs := leanRun(t, []genSource{src})

	var drivers []oracleFunc
	var names []string
	for i, p := range programs {
		drivers = append(drivers, oracleFunc{name: fmt.Sprintf("f%d", i)})
		names = append(names, p.name)
	}
	bin := oracleBuild(t, []string{src.text}, [][]oracleFunc{drivers})
	runs := oracleRun(t, bin, maxBound, names)
	for i, p := range programs {
		if msg := leanCompare(p); msg != "" {
			t.Errorf("%s: %s\n%s", p.name, msg, leanDescribe(p))
		}
		if got := len(p.reported) > 0; got != want[i] {
			t.Errorf("%s: the analyzer reports: %v, and the guard lets the last attempt log: %v\n%s", p.name, got, want[i], p.source)
		}
		r := runs[p.name]
		if r.Cut > 0 {
			t.Errorf("%s: %d runs were cut, want none", p.name, r.Cut)
		}
		if got := len(r.Pairs) > 0; got != want[i] {
			t.Errorf("%s: some run logs an error and returns it: %v, and the guard lets the last attempt log: %v\n%s", p.name, got, want[i], p.source)
		}
	}
}

// leanAnalyze writes each source text as a package of its own, runs the analyzer on all of
// them, and returns the results by the index of the text. It fails the test for anything that is
// not a disagreement: a package that does not compile, or that the analyzer fails on.
//
//declscope:shared // summary_test.go analyzes its helpers with it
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
	// errlogreturn runs buildssa from its own Run and keeps no result, so
	// build the same SSA again from the pass it analyzed.
	result, err := buildssa.Analyzer.Run(res.Pass)
	if err != nil {
		t.Fatal(err)
	}
	info := result.(*buildssa.SSA)
	byName := make(map[string]*ssa.Function)
	for _, fn := range info.SrcFuncs {
		byName[fn.Name()] = fn
	}
	lines := strings.Split(src.text, "\n")
	var out []*leanProgram
	for i := range src.first {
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

// leanOracle holds each report of the walk to a run. A report says that some run logs an error at
// its log call and then returns that error at its return (`reports_genuine`): the oracle must have
// a run that does, for every report of the analyzer and of the model. In a program with no counted
// loop, where every path is a run, so must every log call that the model says is genuine
// (`Prog.genuine`). This is one direction: the walk is silent by design on many log calls that a
// run logs and returns, so a run is no claim on it.
//
// One kind of program is not held. A counted loop that steps away from its bound ends only when
// the counter wraps round, so a claim that no run within the budget backs there is counted, not
// failed (genFunc.genRunaway).
func leanOracle(t *testing.T, sources []genSource, programs []*leanProgram) {
	start := time.Now()
	texts := make([]string, len(sources))
	funcs := make([][]oracleFunc, len(sources))
	for p, src := range sources {
		texts[p] = src.text
		for i, f := range src.funcs {
			funcs[p] = append(funcs[p], oracleFunc{name: fmt.Sprintf("f%d", i), params: f.params, ints: f.ints})
		}
	}
	bin := oracleBuild(t, texts, funcs)
	byName := make(map[string]*leanProgram)
	var names []string
	for _, p := range programs {
		byName[p.name] = p
		names = append(names, p.name)
	}
	reports, first := oracleDeepen(t, bin, names, func(name string, r oracleReport) bool {
		return len(leanUnbacked(byName[name], r)) > 0
	})

	failed, runs := 0, 0
	floors := floorCounts{}
	for _, name := range names {
		p, r := byName[name], reports[name]
		runs += r.Runs
		runaway := sources[p.pkg].funcs[p.index].genRunaway()
		floors.leanAddRuns(p, r, first[name], runaway)
		if wrong := leanUnbacked(p, r); len(wrong) > 0 && !runaway {
			failed++
			if failed <= 5 {
				t.Errorf("%s: no run within a budget of %d calls backs %s\nruns: %d, cut: %d, log and return lines of the runs: %v\n%s",
					p.name, oracleBudgets[len(oracleBudgets)-1], strings.Join(wrong, "; "), r.Runs, r.Cut, r.Pairs, leanDescribe(p))
			}
		}
	}
	if failed > 0 {
		t.Errorf("the runs refute the walk on %d of %d programs", failed, len(programs))
	}
	floors.checkRuns(t, leanOracleMins, len(programs), leanDefaultPrograms)
	for _, name := range slices.Sorted(maps.Keys(leanOracleMaxs)) {
		want := max(1, leanOracleMaxs[name]*len(programs)/leanDefaultPrograms)
		t.Logf("ceiling: %s: %d (at most %d)", name, floors[name], want)
		if floors[name] > want {
			t.Errorf("%s: %d, want at most %d", name, floors[name], want)
		}
	}
	t.Logf("%d programs, %d runs, %d refuted, %v", len(programs), runs, failed, time.Since(start).Round(time.Millisecond))
}

// leanUnbacked lists the claims about p that no run of r backs: each report of the analyzer, each
// report of the model, and each log call that the model says is genuine. A log call under
// branches whose comparisons of a counter contradict is not reported (Prog.dead, #70), so a
// report of a log call that no run reaches counts as wrong.
func leanUnbacked(p *leanProgram, r oracleReport) (wrong []string) {
	report := func(who string, lines map[int]int) {
		for _, log := range slices.Sorted(maps.Keys(lines)) {
			ret := lines[log]
			if !r.oracleHas(log, ret) {
				wrong = append(wrong, fmt.Sprintf("%s report of the log call at line %d, returned at line %d", who, log, ret))
			}
		}
	}
	report("the analyzer's", p.reported)
	if p.skipped != "" {
		return wrong
	}
	report("the model's", leanModelLines(p))
	if leanCounted(p.source) {
		// The model's genuine log calls are of its trails, where a guard on the counter may go
		// either way, and a trail that the counter rules out is no run.
		return wrong
	}
	for _, s := range p.answer.Genuine {
		if log := p.ex.logLine[extractSite{s[0], s[1]}]; !r.oracleLogs(log) {
			wrong = append(wrong, fmt.Sprintf("the model's genuine log call at line %d", log))
		}
	}
	return wrong
}

// leanOracleMaxs are the most programs of a run of leanDefaultPrograms that may have a claim the
// oracle does not fail, by the reason, so that a change that makes more of them fails the test.
var leanOracleMaxs = map[string]int{
	"programs with a runaway loop and a claim no run backs": 60,
}

// leanOracleMins are the least number of programs, or log calls, of each shape that a run of
// leanDefaultPrograms must have, so that the oracle is not passed by runs that back nothing.
var leanOracleMins = map[string]int{
	// Reports that a run backs, and of them those in a loop and in a counted loop, and those that
	// only a run with more than the first budget of calls backs.
	"reports a run backs":                            2400,
	"reports in a loop a run backs":                  570,
	"reports in a counted loop a run backs":          350,
	"reports a run backs only past the first budget": 60,
	// Genuine log calls that the walk leaves silent and a run backs.
	"genuine log calls not reported that a run backs": 470,
	// Log calls that a rejected rule reports, the analyzer does not, and no run within the budget
	// logs and returns: the false reports each rule was rejected for.
	"false reports of the rule that expands a merge":            30,
	"false reports of the rule that compares SSA values":        90,
	"false reports of the rule that reads an edge by reference": 1,
	"false reports of the rule that takes every exit of a loop": 110,
	// Programs whose runs choose the start of a counted loop, and functions with a run cut.
	"programs whose runs choose a loop's start": 1050,
	"programs with a run cut":                   1150,
}

// leanAddRuns counts the shapes of one program and its runs: r at the last budget it ran at, first at
// the first. runaway says it has a counted loop that steps away from its bound.
func (f floorCounts) leanAddRuns(p *leanProgram, r, first oracleReport, runaway bool) {
	if runaway && len(leanUnbacked(p, r)) > 0 {
		f["programs with a runaway loop and a claim no run backs"]++
	}
	if r.Cut > 0 {
		f["programs with a run cut"]++
	}
	if p.skipped != "" {
		return
	}
	if leanCounted(p.source) {
		f["programs whose runs choose a loop's start"]++
	}
	loops, counted := floorLoopBlocks(p), floorCountedBlocks(p)
	reported := make(map[[2]int]bool)
	for _, rep := range p.answer.Reports {
		reported[rep.Site] = true
		log, ret := p.ex.logLine[extractSite{rep.Site[0], rep.Site[1]}], p.ex.retLine[rep.Ret]
		if !r.oracleHas(log, ret) {
			continue
		}
		f["reports a run backs"]++
		if !first.oracleHas(log, ret) {
			f["reports a run backs only past the first budget"]++
		}
		if loops[rep.Site[0]] {
			f["reports in a loop a run backs"]++
		}
		if counted[rep.Site[0]] {
			f["reports in a counted loop a run backs"]++
		}
	}
	for _, s := range p.answer.Genuine {
		if !reported[s] && r.oracleLogs(p.ex.logLine[extractSite{s[0], s[1]}]) {
			f["genuine log calls not reported that a run backs"]++
		}
	}
	if runaway {
		// Its runs past the budget are not known, so no run refutes a rule there.
		return
	}
	for _, rule := range []struct {
		name  string
		sites [][2]int
	}{
		{"false reports of the rule that expands a merge", p.answer.Expand},
		{"false reports of the rule that compares SSA values", p.answer.Naive},
		{"false reports of the rule that reads an edge by reference", p.answer.ByRef},
		{"false reports of the rule that takes every exit of a loop", p.answer.NoExits},
	} {
		for _, s := range rule.sites {
			if !reported[s] && !r.oracleLogs(p.ex.logLine[extractSite{s[0], s[1]}]) {
				f[rule.name]++
			}
		}
	}
}

// leanCounted reports whether a function takes the start of a counted loop.
func leanCounted(source string) bool { return strings.Contains(source, "s0 int") }
