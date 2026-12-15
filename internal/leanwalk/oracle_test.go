//go:build leanmodel

package leanwalk

import (
	"bytes"
	"context"
	_ "embed"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

// The oracle runs the generated programs. The walk test and the summary test hold the analyzer
// to the Lean model, and the model's theorems hold for its semantics of a program: a run is a path
// along the edges, and each condition may go either way. The oracle holds both to what the Go
// program does when it runs. It builds the generated packages into a module of their own, with a
// logger and a return that record the error they get (testdata/oracle/rt), and runs each function
// once for every choice of c() and of the start of each counted loop, up to a budget of c() calls.
//
// It runs generated code only. Run it where a program may run: locally, in a sandbox with no
// network, and in CI as it is.

//go:embed testdata/oracle/rt/rt.go
var oracleRuntime string

// oracleBudgets are the budgets of c() calls, one after the other. The first runs every function,
// and each later one runs again only the functions with a claim that no run backs yet. A run costs
// about twice as much for each call more.
var oracleBudgets = []int{8, 12, 16}

// oracleRunLimit bounds one run of the binary on a group of functions. A whole run takes seconds.
const oracleRunLimit = 3 * time.Minute

// oracleReport is what the runs of one function did (rt.Report).
type oracleReport struct {
	Fn       string   `json:"fn"`
	Runs     int      `json:"runs"`
	Cut      int      `json:"cut"`
	Pairs    [][2]int `json:"pairs"`
	Reached  []int    `json:"reached"`
	Logged   []int    `json:"logged"`
	Returned []int    `json:"returned"`
}

// oracleHas reports whether some run logged an error at line log and returned it at line ret.
func (r oracleReport) oracleHas(log, ret int) bool {
	return slices.Contains(r.Pairs, [2]int{log, ret})
}

// oracleLogs reports whether some run logged an error at line log and returned it.
func (r oracleReport) oracleLogs(log int) bool {
	return slices.ContainsFunc(r.Pairs, func(p [2]int) bool { return p[0] == log })
}

// oracleFunc is one generated function to run: its name in its package, and how many error and
// int parameters it takes.
type oracleFunc struct {
	name         string
	params, ints int
}

var (
	oracleSink   = regexp.MustCompile(`^(\t+)sink\((.+)\)$`)
	oracleReturn = regexp.MustCompile(`^(\t+)return (.+)$`)
	oracleOpen   = regexp.MustCompile(`^(func .*|\t+for .*)\{$`)
)

// oracleRewrite turns the text of a generated package into the one the oracle runs. Every line
// keeps its number, so that a line the oracle records is the line the analyzer and the model name.
// The header becomes blank lines, since the oracle declares sink, mk and c in a file of its own. A
// log call and a return pass their line on, and a function and a loop count a step.
func oracleRewrite(text string) (string, error) {
	header := strings.Split(strings.TrimRight(genHeader, "\n"), "\n")
	lines := strings.Split(text, "\n")
	if len(lines) < len(header) || !slices.Equal(lines[:len(header)], header) {
		return "", fmt.Errorf("the package does not start with genHeader")
	}
	for i := range header {
		lines[i] = ""
	}
	lines[0] = "package gen"
	for i := len(header); i < len(lines); i++ {
		l := lines[i]
		switch {
		case oracleSink.MatchString(l):
			lines[i] = oracleSink.ReplaceAllString(l, fmt.Sprintf("${1}sink(%d, ${2})", i+1))
		case oracleReturn.MatchString(l):
			lines[i] = oracleReturn.ReplaceAllString(l, fmt.Sprintf("${1}return ret(%d, ${2})", i+1))
		case oracleOpen.MatchString(l):
			lines[i] = l + " tick()"
		case strings.Contains(l, "sink(") || strings.Contains(l, "return"):
			return "", fmt.Errorf("line %d logs or returns in a form the oracle does not read: %q", i+1, l)
		}
	}
	return strings.Join(lines, "\n"), nil
}

// oracleStubs is the file of each generated package that ties it to the runtime, and lists a
// driver for each function to run.
func oracleStubs(funcs []oracleFunc) string {
	var b strings.Builder
	b.WriteString(`package gen

import "oracle/rt"

func sink(line int, err error)      { rt.Log(line, err) }
func ret(line int, err error) error { rt.Ret(line, err); return err }
func mk() error                     { return rt.Mk() }
func c() bool                       { return rt.C() }
func tick()                         { rt.Tick() }

var Drivers = map[string]rt.Driver{
`)
	for _, f := range funcs {
		var args []string
		for k := range f.params {
			args = append(args, fmt.Sprintf("p[%d]", k))
		}
		for range f.ints {
			args = append(args, "rt.Int()")
		}
		fmt.Fprintf(&b, "\t%q: {Inputs: %d, Run: func(p []error) { %s(%s) }},\n", f.name, f.params, f.name, strings.Join(args, ", "))
	}
	b.WriteString("}\n")
	return b.String()
}

// oracleBuild writes each text as a package of a module, with the functions to run, and builds
// it. It returns the binary.
func oracleBuild(t *testing.T, texts []string, funcs [][]oracleFunc) string {
	t.Helper()
	dir := t.TempDir()
	write := func(name, body string) {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module oracle\n\ngo 1.27\n")
	write("rt/rt.go", oracleRuntime)
	var main strings.Builder
	main.WriteString("package main\n\nimport (\n\t\"oracle/rt\"\n")
	for p, text := range texts {
		gen, err := oracleRewrite(text)
		if err != nil {
			t.Fatalf("gen%d: %v", p, err)
		}
		write(fmt.Sprintf("gen%d/gen.go", p), gen)
		write(fmt.Sprintf("gen%d/oracle.go", p), oracleStubs(funcs[p]))
		fmt.Fprintf(&main, "\tgen%d \"oracle/gen%d\"\n", p, p)
	}
	main.WriteString(")\n\nfunc main() {\n\tdrivers := map[string]rt.Driver{}\n")
	for p := range texts {
		fmt.Fprintf(&main, "\tfor name, d := range gen%d.Drivers {\n\t\tdrivers[\"gen%d.\"+name] = d\n\t}\n", p, p)
	}
	main.WriteString("\trt.Main(drivers)\n}\n")
	write("main.go", main.String())

	bin := filepath.Join(dir, "oracle.bin")
	build := exec.Command("go", "build", "-o", bin, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "GOFLAGS=", "GOWORK=off", "GOTOOLCHAIN=local", "GOPROXY=off", "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("building the generated programs: %v\n%s", err, out)
	}
	return bin
}

// oracleRun runs the functions of keys on the binary with a budget of c() calls, in groups, one
// process to a CPU, and returns their reports by key.
func oracleRun(t *testing.T, bin string, budget int, keys []string) map[string]oracleReport {
	t.Helper()
	shards := min(runtime.NumCPU(), len(keys))
	outs := make([][]byte, shards)
	errs := make([]error, shards)
	var wg sync.WaitGroup
	for s := range shards {
		var group []string
		for i := s; i < len(keys); i += shards {
			group = append(group, keys[i])
		}
		wg.Go(func() {
			var stderr bytes.Buffer
			// A generated program that never ends would hold the test, and a control, until the CI
			// job's limit. Fail it here instead, naming the functions.
			ctx, cancel := context.WithTimeout(context.Background(), oracleRunLimit)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin, append([]string{fmt.Sprint(budget)}, group...)...)
			cmd.Stderr = &stderr
			cmd.WaitDelay = 10 * time.Second
			outs[s], errs[s] = cmd.Output()
			if ctx.Err() != nil {
				errs[s] = fmt.Errorf("the generated programs %v did not end within %v", group, oracleRunLimit)
			} else if errs[s] != nil {
				errs[s] = fmt.Errorf("%w\n%s", errs[s], stderr.String())
			}
		})
	}
	wg.Wait()
	reports := make(map[string]oracleReport)
	for s := range shards {
		if errs[s] != nil {
			t.Fatalf("running the generated programs: %v", errs[s])
		}
		for line := range bytes.Lines(outs[s]) {
			var r oracleReport
			if err := json.Unmarshal(line, &r); err != nil {
				t.Fatalf("a report that is not JSON: %q: %v", line, err)
			}
			reports[r.Fn] = r
		}
	}
	if len(reports) != len(keys) {
		t.Fatalf("the oracle reported on %d of %d functions", len(reports), len(keys))
	}
	return reports
}

// oracleDeepen runs every function at the first budget, and then, at each later budget, the
// functions for which open still finds a claim that no run backs. It returns the last report of
// each function, and the report of the first budget.
func oracleDeepen(t *testing.T, bin string, keys []string, open func(key string, r oracleReport) bool) (last, first map[string]oracleReport) {
	t.Helper()
	first = oracleRun(t, bin, oracleBudgets[0], keys)
	reports := maps.Clone(first)
	for _, budget := range oracleBudgets[1:] {
		var again []string
		for _, k := range slices.Sorted(maps.Keys(reports)) {
			if open(k, reports[k]) {
				again = append(again, k)
			}
		}
		if len(again) == 0 {
			break
		}
		maps.Copy(reports, oracleRun(t, bin, budget, again))
	}
	return reports, first
}

// oracleRunaway reports whether a function has a counted loop whose counter steps away from its
// bound: `for i0 := s0; i0 > 1; i0++`. Once it is entered it runs until the counter wraps round,
// which no budget reaches, so a claim that only such a run backs is out of the oracle's reach.
func oracleRunaway(l []genStmt) bool {
	for _, s := range l {
		if c := s.count; c != nil {
			if c.step > 0 && (c.op == ">" || c.op == ">=") || c.step < 0 && (c.op == "<" || c.op == "<=") {
				return true
			}
		}
		if slices.ContainsFunc(s.arms, oracleRunaway) {
			return true
		}
	}
	return false
}

// oracleWalk holds each report of the walk to a run. A report says that some run logs an error at
// its log call and then returns that error at its return (`reports_genuine`): the oracle must have
// a run that does, for every report of the analyzer and of the model. In a program with no counted
// loop, where every path is a run, so must every log call that the model says is genuine
// (`Prog.genuine`). This is one direction: the walk is silent by design on many log calls that a
// run logs and returns, so a run is no claim on it.
//
// Two kinds of program are not held. On a φ-node that reads a φ-node of its own cycle the analyzer
// is wrong (#60), so its reports there are only counted, and those no run backs. A counted loop
// that steps away from its bound ends only when the counter wraps round, so a claim that no run
// within the budget backs there is counted too, not failed (oracleRunaway).
func oracleWalk(t *testing.T, sources []genSource, programs []*leanProgram) {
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
		wrong, dead := oracleUnbacked(byName[name], r)
		return len(wrong)+len(dead) > 0
	})

	failed, runs := 0, 0
	floors := floorCounts{}
	for _, name := range names {
		p, r := byName[name], reports[name]
		runs += r.Runs
		runaway := oracleRunaway(sources[p.pkg].funcs[p.index].body)
		floors.addRuns(p, r, first[name], runaway)
		if p.skipped == leanSkipScc {
			continue
		}
		if wrong, _ := oracleUnbacked(p, r); len(wrong) > 0 && !runaway {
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
	floors.checkRuns(t, oracleWalkMins, len(programs), leanDefaultPrograms)
	for _, name := range slices.Sorted(maps.Keys(oracleWalkMaxs)) {
		want := max(1, oracleWalkMaxs[name]*len(programs)/leanDefaultPrograms)
		t.Logf("ceiling: %s: %d (at most %d)", name, floors[name], want)
		if floors[name] > want {
			t.Errorf("%s: %d, want at most %d", name, floors[name], want)
		}
	}
	t.Logf("%d programs, %d runs, %d refuted, %v", len(programs), runs, failed, time.Since(start).Round(time.Millisecond))
}

// oracleUnbacked lists the claims about p that no run of r backs: each report of the analyzer, each
// report of the model, and each log call that the model says is genuine. dead lists apart the
// reports of a log call that no run reaches, in a program with a counted loop: the walk reads the
// counter for the exits after the log only, and a branch that the loop condition rules out is a
// path of the model and no run (#70).
func oracleUnbacked(p *leanProgram, r oracleReport) (wrong, dead []string) {
	counted := oracleCounted(p.source)
	report := func(who string, lines map[int]int) {
		for _, log := range slices.Sorted(maps.Keys(lines)) {
			ret := lines[log]
			if r.oracleHas(log, ret) {
				continue
			}
			msg := fmt.Sprintf("%s report of the log call at line %d, returned at line %d", who, log, ret)
			if counted && !slices.Contains(r.Reached, log) {
				dead = append(dead, msg)
			} else {
				wrong = append(wrong, msg)
			}
		}
	}
	report("the analyzer's", p.reported)
	if p.skipped != "" {
		return wrong, dead
	}
	report("the model's", leanModelLines(p))
	if counted {
		// A path that a guard on the counter rules out is a trail of the model and no run.
		return wrong, dead
	}
	for _, s := range p.answer.Genuine {
		if log := p.ex.logLine[extractSite{s[0], s[1]}]; !r.oracleLogs(log) {
			wrong = append(wrong, fmt.Sprintf("the model's genuine log call at line %d", log))
		}
	}
	return wrong, dead
}

// oracleDead counts the programs with a report of a log call that no run reaches (#70), which the
// oracle does not fail.
const oracleDead = "programs with a report of a log call that no run reaches (#70)"

// oracleWalkMaxs are the most programs of a run of leanDefaultPrograms that may have a claim the
// oracle does not fail, by the reason, so that a change that makes more of them fails the test.
var oracleWalkMaxs = map[string]int{
	oracleDead: 10,
	"programs with a runaway loop and a claim no run backs": 60,
}

// oracleWalkMins are the least number of programs, or log calls, of each shape that a run of
// leanDefaultPrograms must have, so that the oracle is not passed by runs that back nothing.
var oracleWalkMins = map[string]int{
	// Reports that a run backs, and of them those in a loop and in a counted loop, and those that
	// only a run with more than the first budget of calls backs.
	"reports a run backs":                            2400,
	"reports in a loop a run backs":                  570,
	"reports in a counted loop a run backs":          350,
	"reports a run backs only past the first budget": 60,
	// Genuine log calls that the walk leaves silent and a run backs.
	"genuine log calls not reported that a run backs": 470,
	// Programs whose runs choose the start of a counted loop, and functions with a run cut.
	"programs whose runs choose a loop's start": 1050,
	"programs with a run cut":                   1150,
	// The analyzer's reports on a φ-node that reads a φ-node of its own cycle that no run backs
	// (#60, `swap_unsound`).
	"reports of the analyzer on a swap that no run backs": 2,
}

// addRuns counts the shapes of one program and its runs: r at the last budget it ran at, first at
// the first. runaway says it has a counted loop that steps away from its bound.
func (f floorCounts) addRuns(p *leanProgram, r, first oracleReport, runaway bool) {
	wrong, dead := oracleUnbacked(p, r)
	if runaway && len(wrong)+len(dead) > 0 {
		f["programs with a runaway loop and a claim no run backs"]++
	} else if len(dead) > 0 && p.skipped != leanSkipScc {
		f[oracleDead]++
	}
	if r.Cut > 0 {
		f["programs with a run cut"]++
	}
	if p.skipped == leanSkipScc {
		for log, ret := range p.reported {
			if !r.oracleHas(log, ret) {
				f["reports of the analyzer on a swap that no run backs"]++
			}
		}
		return
	}
	if p.skipped != "" {
		return
	}
	if oracleCounted(p.source) {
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
}

// oracleCounted reports whether a function takes the start of a counted loop.
func oracleCounted(source string) bool { return strings.Contains(source, "s0 int") }

// checkRuns fails the test for each shape of mins under its floor, scaled as check scales.
func (f floorCounts) checkRuns(t *testing.T, mins map[string]int, programs, forPrograms int) {
	t.Helper()
	for _, name := range slices.Sorted(maps.Keys(f)) {
		if _, ok := mins[name]; !ok {
			t.Logf("count: %s: %d", name, f[name])
		}
	}
	for _, name := range slices.Sorted(maps.Keys(mins)) {
		want := max(1, mins[name]*programs/forPrograms)
		t.Logf("floor: %s: %d (at least %d)", name, f[name], want)
		if f[name] < want {
			t.Errorf("%s: %d, want at least %d: the runs do not have this shape often enough", name, f[name], want)
		}
	}
}

// oracleSummary holds the summary of each helper to its runs, which hand the helper a new error for
// each input. `logs` is a must field: where the model says a helper logs an input, every run that
// returns logged it, in the helper or in a helper it called (`Sys.logs_sound`). That theorem
// assumes `carriesSoundB`, and a cluster where it fails reads a logged call result by may-flow
// (#62), so a log that a run refutes there is counted, not failed. `flows` is a may field: where a
// run returns an input, the model says the input may reach the result (`Sys.flows_sound`).
// Neither has a claim that a run must back, so the helpers run at the first budget only.
func oracleSummary(t *testing.T, sources []genSummarySource, clusters []*summaryCluster) {
	start := time.Now()
	texts := make([]string, len(sources))
	funcs := make([][]oracleFunc, len(sources))
	for p, src := range sources {
		texts[p] = src.text
		for i, f := range src.funcs {
			funcs[p] = append(funcs[p], oracleFunc{name: fmt.Sprintf("f%d", i), params: f.params})
		}
	}
	bin := oracleBuild(t, texts, funcs)
	var names []string
	for _, c := range clusters {
		for _, h := range c.helpers {
			names = append(names, h.name)
		}
	}
	reports := oracleRun(t, bin, oracleBudgets[0], names)

	failed, helpers, runs := 0, 0, 0
	floors := floorCounts{}
	for _, c := range clusters {
		for _, h := range c.helpers {
			helpers++
			r := reports[h.name]
			runs += r.Runs
			wrong := oracleRefutes(h, r, c.answer.CarriesSound, floors)
			if len(wrong) > 0 {
				failed++
				if failed <= 5 {
					t.Errorf("%s: %s\nruns: %d, cut: %d, runs that log each input: %v, that return it: %v\n%s",
						h.name, strings.Join(wrong, "; "), r.Runs, r.Cut, r.Logged, r.Returned, summaryDescribe(c))
				}
			}
		}
	}
	if failed > 0 {
		t.Errorf("the runs refute the summary of %d of %d helpers", failed, helpers)
	}
	floors.checkRuns(t, oracleSummaryMins, helpers, summaryDefaultPrograms)
	t.Logf("%d helpers, %d runs, %d refuted, %v", helpers, runs, failed, time.Since(start).Round(time.Millisecond))
}

// oracleRefutes lists what the runs of r refute of the model's summary of h, and counts the shapes
// of h and its runs. carriesSound is the model's `carriesSoundB` for h's cluster.
func oracleRefutes(h *summaryHelper, r oracleReport, carriesSound bool, floors floorCounts) []string {
	if r.Cut > 0 {
		floors["helpers with a run cut"]++
	}
	if r.Runs == 0 {
		floors["helpers with no run that returns"]++
		return nil
	}
	var out []string
	for k, rules := range h.answer {
		every := r.Logged[k] == r.Runs
		switch {
		case rules.Must && every:
			floors["inputs the summary logs and every run logs"]++
		case rules.Must && carriesSound:
			out = append(out, fmt.Sprintf("input %d: the model says logs, and %d of %d runs do not log it", k, r.Runs-r.Logged[k], r.Runs))
		case rules.Must:
			floors["inputs the summary logs that a run does not, where a logged call result is read by may-flow (#62)"]++
		case every:
			floors["inputs every run logs that the summary leaves out"]++
		}
	}
	for k, fl := range h.flows {
		switch {
		case r.Returned[k] > 0 && fl.May:
			floors["inputs a run returns that may reach the result"]++
		case r.Returned[k] > 0:
			out = append(out, fmt.Sprintf("input %d: %d runs return it, and the model says it does not reach the result", k, r.Returned[k]))
		case fl.May:
			floors["inputs that may reach the result and no run returns"]++
		}
	}
	return out
}

// oracleSummaryMins are the least number of helpers, or inputs, of each shape that a run of
// summaryDefaultPrograms must have.
var oracleSummaryMins = map[string]int{
	// A must claim that runs back, and a log every run makes that the summary leaves out, as it
	// does for a recursive helper (`recursive_miss`).
	"inputs the summary logs and every run logs":        700,
	"inputs every run logs that the summary leaves out": 50,
	// A may claim that a run backs, and one that no run does.
	"inputs a run returns that may reach the result":      550,
	"inputs that may reach the result and no run returns": 110,
	// A helper that calls itself or another forever on some choices.
	"helpers with a run cut": 900,
}
