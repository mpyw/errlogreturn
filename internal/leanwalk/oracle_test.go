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
// What the runs must back sits with each test: leanOracle in lean_test.go, and summaryOracle in
// summary_test.go.
//
// It runs generated code only. Run it where a program may run: locally, in a sandbox with no
// network, and in CI as it is.

//go:embed testdata/oracle/rt/rt.go
var oracleRuntime string

// oracleBudgets are the budgets of c() calls, one after the other. The first runs every function,
// and each later one runs again only the functions with a claim that no run backs yet. A run costs
// about twice as much for each call more.
//
//declscope:shared // lean_test.go and summary_test.go run at these budgets
var oracleBudgets = []int{8, 12, 16}

// oracleRunLimit bounds one run of the binary on a group of functions. A whole run takes seconds.
const oracleRunLimit = 3 * time.Minute

// oracleReport is what the runs of one function did (rt.Report).
//
//declscope:shared // lean_test.go and summary_test.go read the runs with it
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
//
//declscope:shared // lean_test.go backs each report with it
func (r oracleReport) oracleHas(log, ret int) bool {
	return slices.Contains(r.Pairs, [2]int{log, ret})
}

// oracleLogs reports whether some run logged an error at line log and returned it.
//
//declscope:shared // lean_test.go backs each genuine log call with it
func (r oracleReport) oracleLogs(log int) bool {
	return slices.ContainsFunc(r.Pairs, func(p [2]int) bool { return p[0] == log })
}

// oracleFunc is one generated function to run: its name in its package, and how many error and
// int parameters it takes.
//
//declscope:shared // lean_test.go and summary_test.go list the functions to run with it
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
//
//declscope:shared // lean_test.go and summary_test.go build their programs with it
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
//
//declscope:shared // summary_test.go runs its helpers at the first budget with it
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
//
//declscope:shared // lean_test.go runs its programs with it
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
