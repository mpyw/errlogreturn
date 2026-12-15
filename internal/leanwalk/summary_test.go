//go:build leanmodel

package leanwalk

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/leanmodel"
)

// summaryDefaultPrograms is how many helpers a run generates when ELR_LEAN_SUMMARIES is not
// set.
const summaryDefaultPrograms = 3000

// summaryRules is what the model says of one input of a helper: the summary's `logs`, and
// what each rejected rule would say (`MustLog.lean`, `Sys.lean`).
type summaryRules struct {
	// Must is `summaryLogs`: the analyzer's rule, in the order the analyzer meets the helpers.
	Must bool `json:"must"`
	// NoNil is the rule without `summaryNilEdge`.
	NoNil bool `json:"noNil"`
	// NonNil is the rule that takes the side where the input is not nil for the nil edge.
	NonNil bool `json:"nonNil"`
	// May is the rule that counts a log on some path (`may_unsound`).
	May bool `json:"may"`
	// MergeAny is the rule that counts a merge one edge of which carries the input
	// (`merge_any_edge_unsound`).
	MergeAny bool `json:"mergeAny"`
	// Opt is the rule that assumes the summary it builds, for a call of the function itself
	// and for a call that comes back to it (`recursive_miss`, `mutual_miss`).
	Opt bool `json:"opt"`
	// Reversed is Must when the helpers are met in the other order (`order_matters`).
	Reversed bool `json:"reversed"`
	// NoCalls is the rule that reads nothing from a call of a helper.
	NoCalls bool `json:"noCalls"`
	// WrongArg is the rule that reads the summary of the first input of the callee for every
	// argument of a call.
	WrongArg bool `json:"wrongArg"`
	// NoResult is the rule that reads a logged call result as carrying nothing (`carries`), which
	// the analyzer's rule reads through what the callee returns on every return (`mustFlowsAll`).
	NoResult bool `json:"noResult"`
	// MayResult is the rule that reads a logged call result through the callee's `flows`, a
	// may-flow, which the analyzer had (`pick_unsound`, #62).
	MayResult bool `json:"mayResult"`
	// NilGuard is the rule that lets a return of nil off only on the nil edge of the input, for
	// what a logged call result carries (`Sys.guardLogs`). A run never takes that edge, so a log
	// a run refutes where Must says logged and NilGuard does not rests on a return of nil that the
	// run took, which the analyzer reads as asking nothing (`opaqueNilWrap_logs`, #62).
	NilGuard bool `json:"nilGuard"`
}

// summaryFlows is what the model says of whether one input of a helper may reach its result.
type summaryFlows struct {
	// May is the summary's `flows` (`Sys.flowsAll`).
	May bool `json:"may"`
	// MustMerge is the rule that reads a φ-node as reaching an input only when every edge does.
	MustMerge bool `json:"mustMerge"`
	// NoCalls is the rule that reads a call result as reaching no input.
	NoCalls bool `json:"noCalls"`
}

// summaryFunc is the model's answer for one helper.
type summaryFunc struct {
	Logs  []summaryRules `json:"logs"`
	Flows []summaryFlows `json:"flows"`
}

// summaryAnswer is the model's answer to a request about one cluster of helpers.
type summaryAnswer struct {
	WellFormed bool          `json:"wellFormed"`
	Why        string        `json:"why"`
	OptFix     bool          `json:"optFix"`
	FlowsFix   bool          `json:"flowsFix"`
	Funcs      []summaryFunc `json:"funcs"`
}

// summaryHelper is one generated helper with the model's answer for it.
type summaryHelper struct {
	name   string
	source string
	ex     extracted
	// number is the helper's number in the package.
	number int
	answer []summaryRules
	flows  []summaryFlows
	// reported says, for each input, whether the analyzer reported the call in its caller, and
	// flowReported whether it reported the log of the result in its flow caller.
	reported, flowReported []bool
	// callees are the helpers it calls, by number in the package.
	callees []int
}

// summaryCluster is a cluster of helpers, which the model gets as one system.
type summaryCluster struct {
	helpers []*summaryHelper
	answer  summaryAnswer
}

// TestSummaryAgreesWithLean holds the analyzer's summary of what a helper logs, and of what it may
// return, to the Lean model of it. The helpers come in clusters that call each other. Each helper
// has two callers for each of its error parameters. The first hands the helper a fresh error, and
// returns it after the call. The analyzer reports that call exactly when the helper's summary says
// the parameter is logged (`logs`). The second logs the helper's result and returns the parameter.
// The analyzer reports that log call exactly when the summary says the parameter may reach the
// result (`flows`). So the reports are what the summary says. The model gets the SSA of a cluster as
// a system of functions, summarizes it in the order the analyzer does, and says what
// `Sys.analyzeAll` and `Sys.flowsAll` say of each parameter. The two must agree on every helper.
//
// ELR_LEAN_SEED picks the programs, and ELR_LEAN_SUMMARIES says how many helpers there are. A
// run of fewer helpers than the default has its floors scaled down with it. The subtest
// MatchesRuns then runs the helpers, and holds the summary to the runs (summaryOracle).
func TestSummaryAgreesWithLean(t *testing.T) {
	seed := leanEnvInt(t, "ELR_LEAN_SEED", 1)
	total := leanEnvInt(t, "ELR_LEAN_SUMMARIES", summaryDefaultPrograms)
	packages := (total + leanPackageSize - 1) / leanPackageSize
	start := time.Now()

	var sources []genSummarySource
	for p := range packages {
		r := rand.New(rand.NewPCG(uint64(seed), uint64(p)+1<<32))
		sources = append(sources, genSummaryPackage(r, min(leanPackageSize, total-p*leanPackageSize)))
	}
	clusters := summaryRun(t, sources)

	failed, helpers := 0, 0
	floors := floorCounts{}
	for _, c := range clusters {
		floors.addSummaryCluster(c)
		cycles := summaryCycles(c)
		for k, h := range c.helpers {
			helpers++
			floors.addSummary(h, cycles[k])
			if msg := summaryCompare(h); msg != "" {
				failed++
				if failed <= 5 {
					t.Errorf("%s: %s\n%s", h.name, msg, summaryDescribe(c))
				}
			}
		}
	}
	if failed > 0 {
		t.Errorf("the analyzer and the model disagree on %d of %d helpers", failed, helpers)
	}
	floors.checkSummary(t, helpers, summaryDefaultPrograms)
	t.Logf("%d helpers in %d clusters, %d disagreements, %v", helpers, len(clusters), failed, time.Since(start).Round(time.Millisecond))
	t.Run("MatchesRuns", func(t *testing.T) { summaryOracle(t, sources, clusters) })
}

// summaryRun runs the analyzer on each package, extracts every helper from the SSA, and asks the
// model about each cluster. It fails the test for anything that is not a disagreement.
func summaryRun(t *testing.T, sources []genSummarySource) []*summaryCluster {
	t.Helper()
	texts := make([]string, len(sources))
	for p, src := range sources {
		texts[p] = src.text
	}
	results := leanAnalyze(t, texts)

	var clusters []*summaryCluster
	for p, res := range results {
		clusters = append(clusters, summaryExtract(t, p, sources[p], res)...)
	}

	requests := make([]map[string]any, len(clusters))
	for i, c := range clusters {
		funcs := make([]map[string]any, len(c.helpers))
		for j, h := range c.helpers {
			funcs[j] = map[string]any{
				"prog":   h.ex.prog,
				"inputs": summaryList(h.ex.inputs),
				"asks":   summaryList(h.ex.asks),
			}
		}
		requests[i] = map[string]any{"fn": "sys", "funcs": funcs}
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		c := clusters[i]
		if err := json.Unmarshal(raw, &c.answer); err != nil {
			t.Fatalf("%s: the model's answer %s: %v", c.helpers[0].name, raw, err)
		}
		if !c.answer.WellFormed {
			t.Fatalf("%s: the model finds the extracted cluster malformed: %s\n%s", c.helpers[0].name, c.answer.Why, summaryDescribe(c))
		}
		if !c.answer.OptFix {
			t.Fatalf("%s: the summary that assumes what it builds is not one the rule accepts, which its soundness needs (opt_sound)\n%s", c.helpers[0].name, summaryDescribe(c))
		}
		if !c.answer.FlowsFix {
			t.Fatalf("%s: the model's flows are not closed under the rule, which their soundness needs (flowsAll_sound)\n%s", c.helpers[0].name, summaryDescribe(c))
		}
		if len(c.answer.Funcs) != len(c.helpers) {
			t.Fatalf("%s: the model answered for %d of %d helpers", c.helpers[0].name, len(c.answer.Funcs), len(c.helpers))
		}
		for j, h := range c.helpers {
			h.answer, h.flows = c.answer.Funcs[j].Logs, c.answer.Funcs[j].Flows
			if len(h.answer) != len(h.ex.inputs) || len(h.flows) != len(h.ex.inputs) {
				t.Fatalf("%s: the model answered for %d and %d of %d inputs", h.name, len(h.answer), len(h.flows), len(h.ex.inputs))
			}
		}
	}
	return clusters
}

// summaryList is l as a JSON array, which is `[]` and not `null` for an empty list.
func summaryList(l []int) []int {
	if l == nil {
		return []int{}
	}
	return l
}

// summaryExtract extracts every helper of one analyzed package and reads, for each input, whether
// the analyzer reported the call in its caller. It returns the package's clusters.
func summaryExtract(t *testing.T, p int, src genSummarySource, res *analysistest.Result) []*summaryCluster {
	t.Helper()
	info, ok := res.Pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	if !ok {
		t.Fatal("the pass has no SSA")
	}
	byName := make(map[string]*ssa.Function)
	for _, fn := range info.SrcFuncs {
		byName[fn.Name()] = fn
	}
	reportedLine := make(map[int]bool)
	for _, d := range res.Diagnostics {
		reportedLine[res.Pass.Fset.Position(d.Pos).Line] = true
	}
	lines := strings.Split(src.text, "\n")
	var out []*summaryCluster
	for _, cl := range src.clusters {
		c := &summaryCluster{}
		for i := cl.first; i < cl.first+cl.size; i++ {
			f := src.funcs[i]
			name := fmt.Sprintf("f%d", i)
			fn := byName[name]
			if fn == nil {
				t.Fatalf("gen%d: no SSA for %s", p, name)
			}
			ex, err := extractFuncIn(res.Pass.Fset, fn, cl.first)
			text := strings.Join(lines[src.first[i]-1:src.last[i]], "\n")
			if err != nil {
				t.Fatalf("gen%d: %v\n%s", p, err, text)
			}
			if len(ex.inputs) != f.params {
				t.Fatalf("gen%d.%s: %d error parameters in the SSA, %d in the source\n%s", p, name, len(ex.inputs), f.params, text)
			}
			h := &summaryHelper{
				name: fmt.Sprintf("gen%d.%s", p, name), source: text, ex: ex,
				number: i, reported: make([]bool, f.params), flowReported: make([]bool, f.params),
			}
			for _, k := range ex.asks {
				h.callees = append(h.callees, cl.first+k)
			}
			for _, caller := range src.callers {
				if caller.helper == i {
					h.reported[caller.input] = reportedLine[caller.line]
				}
			}
			for _, caller := range src.flowCallers {
				if caller.helper == i {
					h.flowReported[caller.input] = reportedLine[caller.line]
				}
			}
			c.helpers = append(c.helpers, h)
		}
		out = append(out, c)
	}
	return out
}

// summaryCompare returns what is wrong when the analyzer reports the call in a caller that the
// model does not, or the other way round, or the empty string.
func summaryCompare(h *summaryHelper) string {
	var wrong []string
	for j, rules := range h.answer {
		if rules.Must != h.reported[j] {
			wrong = append(wrong, fmt.Sprintf("input %d: the model says logs=%v, the analyzer reports the call=%v", j, rules.Must, h.reported[j]))
		}
	}
	for j, fl := range h.flows {
		if fl.May != h.flowReported[j] {
			wrong = append(wrong, fmt.Sprintf("input %d: the model says flows=%v, the analyzer reports the log of the result=%v", j, fl.May, h.flowReported[j]))
		}
	}
	return strings.Join(wrong, "; ")
}

// summaryDescribe prints each helper of c: its source, the model's program, the callees it asks
// for, and both answers.
func summaryDescribe(c *summaryCluster) string {
	var b strings.Builder
	for _, o := range c.helpers {
		prog, _ := json.Marshal(o.ex.prog)
		rules, _ := json.Marshal(o.answer)
		flows, _ := json.Marshal(o.flows)
		fmt.Fprintf(&b, "source of %s:\n%s\nprogram: %s\nasks: %v\nmodel: %s\nmodel flows: %s\nanalyzer reports the call for each input: %v\nanalyzer reports the log of the result for each input: %v\n", o.name, o.source, prog, o.ex.asks, rules, flows, o.reported, o.flowReported)
	}
	return b.String()
}

// summaryFloorMins are the least number of inputs, or helpers, of each shape that a run of
// summaryDefaultPrograms must have, counted from the model's answers, so that a shape the
// generator never writes fails the test, instead of passing it by not being tried.
var summaryFloorMins = map[string]int{
	// Both answers of the summary.
	"inputs the summary says are logged":     800,
	"inputs the summary says are not logged": 1500,
	// A helper with a second error parameter that is logged, and one that is not.
	"second parameters logged":     80,
	"second parameters not logged": 200,
	// The nil edge counts: a helper that logs only because an edge is the nil edge of the input
	// (`nil_edge_counts`).
	"logs that rest on a nil edge": 90,
	// The rule that takes the other side for the nil edge says logged, and the summary says not
	// (`nil_side_unsound`).
	"logs that the wrong nil side adds": 25,
	// The may rule and the rule of one edge of a merge say logged, and the summary says not
	// (`may_unsound`, `merge_any_edge_unsound`).
	"logs that the may rule adds":                    200,
	"logs that the rule of one edge of a merge adds": 20,
	// A helper that calls itself, and the log that only the call would give: the recursive
	// helper that the summary leaves silent (`recursive_miss`).
	"helpers that call themselves":                           500,
	"logs of a recursive helper that the summary leaves out": 40,
	// A helper that calls another helper, and a log that only the call gives: the summary is
	// built from the summary of a callee (`compose_logs`).
	"helpers that call another helper":                                700,
	"logs that only a call gives":                                     60,
	"inputs where the callee's first input would give another answer": 10,
	// Mutual recursion: the helpers of a cycle of two or more, the log that only the
	// mutual recursion would give and the summary leaves out (`mutual_miss`), and the clusters
	// whose summary depends on the order the helpers are met in (`order_matters`).
	"helpers in a cycle of two or more":                               300,
	"logs of a mutually recursive helper that the summary leaves out": 20,
	"clusters whose summary depends on the order":                     20,
	// Call results: a helper that keeps one, both answers of `flows`, a flow that only the
	// may reading of a φ-node gives, one that only a call result gives (`flows_sound`), a log
	// that only a logged call result gives, which the callee returns on every return
	// (`wrap_logs`), and one that the may-flow through it adds (`pick_unsound`, #62).
	"helpers that keep the result of a call":                   150,
	"inputs that may reach the result":                         600,
	"inputs that do not reach the result":                      1300,
	"flows through a φ-node":                                   300,
	"flows that only a call result gives":                      20,
	"logs that only a logged call result gives":                1,
	"logs that the may-flow through a logged call result adds": 5,
}

// summaryKeepsResult reports whether the program has a call of a helper whose result it uses.
func summaryKeepsResult(p extractProg) bool {
	for _, b := range p.Blocks {
		for _, in := range b.Body {
			if call, ok := in["callFn"].(map[string]any); ok && call["dst"] != nil {
				return true
			}
		}
	}
	return false
}

func (f floorCounts) addSummaryCluster(c *summaryCluster) {
	for _, h := range c.helpers {
		if slices.ContainsFunc(h.answer, func(r summaryRules) bool { return r.Must != r.Reversed }) {
			f["clusters whose summary depends on the order"]++
			return
		}
	}
}

// summaryCycles reports, for each helper of c, whether it is in a cycle of two or more helpers
// of its cluster.
func summaryCycles(c *summaryCluster) []bool {
	n := len(c.helpers)
	first := c.helpers[0].number
	reach := make([][]bool, n)
	for i, h := range c.helpers {
		reach[i] = make([]bool, n)
		for _, k := range h.callees {
			reach[i][k-first] = true
		}
	}
	for k := range n {
		for i := range n {
			for j := range n {
				if reach[i][k] && reach[k][j] {
					reach[i][j] = true
				}
			}
		}
	}
	out := make([]bool, n)
	for i := range n {
		for j := range n {
			if i != j && reach[i][j] && reach[j][i] {
				out[i] = true
			}
		}
	}
	return out
}

// addSummary counts the shapes of one helper.
func (f floorCounts) addSummary(h *summaryHelper, cycle bool) {
	if cycle {
		f["helpers in a cycle of two or more"]++
	}
	if slices.Contains(h.callees, h.number) {
		f["helpers that call themselves"]++
	}
	if slices.ContainsFunc(h.callees, func(k int) bool { return k != h.number }) {
		f["helpers that call another helper"]++
	}
	if summaryKeepsResult(h.ex.prog) {
		f["helpers that keep the result of a call"]++
	}
	for _, fl := range h.flows {
		if fl.May {
			f["inputs that may reach the result"]++
		} else {
			f["inputs that do not reach the result"]++
		}
		if fl.May && !fl.MustMerge {
			f["flows through a φ-node"]++
		}
		if fl.May && !fl.NoCalls {
			f["flows that only a call result gives"]++
		}
	}
	for j, r := range h.answer {
		if r.Must {
			f["inputs the summary says are logged"]++
		} else {
			f["inputs the summary says are not logged"]++
		}
		if j == 1 {
			if r.Must {
				f["second parameters logged"]++
			} else {
				f["second parameters not logged"]++
			}
		}
		if r.Must && !r.NoNil {
			f["logs that rest on a nil edge"]++
		}
		if r.NonNil && !r.Must {
			f["logs that the wrong nil side adds"]++
		}
		if r.May && !r.Must {
			f["logs that the may rule adds"]++
		}
		if r.MergeAny && !r.Must {
			f["logs that the rule of one edge of a merge adds"]++
		}
		if r.Opt && !r.Must {
			if cycle {
				f["logs of a mutually recursive helper that the summary leaves out"]++
			} else {
				f["logs of a recursive helper that the summary leaves out"]++
			}
		}
		if r.Must && !r.NoCalls {
			f["logs that only a call gives"]++
		}
		if r.WrongArg != r.Must {
			f["inputs where the callee's first input would give another answer"]++
		}
		if r.Must && !r.NoResult {
			f["logs that only a logged call result gives"]++
		}
		if r.MayResult && !r.Must {
			f["logs that the may-flow through a logged call result adds"]++
		}
	}
}

// checkSummary fails the test for each shape under its floor, scaled to the number of helpers the
// run had against the number the floors are written for. It logs every count.
func (f floorCounts) checkSummary(t *testing.T, helpers, forHelpers int) {
	t.Helper()
	names := slices.Sorted(maps.Keys(summaryFloorMins))
	for _, name := range names {
		want := max(1, summaryFloorMins[name]*helpers/forHelpers)
		t.Logf("floor: %s: %d (at least %d)", name, f[name], want)
		if f[name] < want {
			t.Errorf("%s: %d, want at least %d: the generator does not write this shape often enough", name, f[name], want)
		}
	}
}

// summaryOracle holds the summary of each helper to its runs, which hand the helper a new error for
// each input. `logs` is a must field: where the model says a helper logs an input, every run that
// returns logged it, in the helper or in a helper it called (`Sys.logs_sound`, and `wrap_logs`
// for a logged call result, which `logs_sound` leaves out). The one exception is a log of a call
// result that a run refutes by a return of nil the callee took, which the analyzer reads as
// asking nothing (`opaqueNilWrap_logs`, #62): it is counted, not failed, where the summary that
// lets a return of nil off only on the nil edge says the input is not logged (`NilGuard`).
// `flows` is a may field: where a
// run returns an input, the model says the input may reach the result (`Sys.flows_sound`).
// Neither has a claim that a run must back, so the helpers run at the first budget only.
func summaryOracle(t *testing.T, sources []genSummarySource, clusters []*summaryCluster) {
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
			wrong := summaryRefutes(h, r, floors)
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
	floors.checkRuns(t, summaryOracleMins, helpers, summaryDefaultPrograms)
	t.Logf("%d helpers, %d runs, %d refuted, %v", helpers, runs, failed, time.Since(start).Round(time.Millisecond))
}

// summaryRefutes lists what the runs of r refute of the model's summary of h, and counts the shapes
// of h and its runs.
func summaryRefutes(h *summaryHelper, r oracleReport, floors floorCounts) []string {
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
		case rules.Must && !rules.NilGuard:
			floors["inputs the summary logs through a return of nil that a run takes"]++
		case rules.Must:
			out = append(out, fmt.Sprintf("input %d: the model says logs, and %d of %d runs do not log it", k, r.Runs-r.Logged[k], r.Runs))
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

// summaryOracleMins are the least number of helpers, or inputs, of each shape that a run of
// summaryDefaultPrograms must have.
var summaryOracleMins = map[string]int{
	// A must claim that runs back, and a log every run makes that the summary leaves out, as it
	// does for a recursive helper (`recursive_miss`).
	"inputs the summary logs and every run logs":        300,
	"inputs every run logs that the summary leaves out": 50,
	// A may claim that a run backs, and one that no run does.
	"inputs a run returns that may reach the result":      240,
	"inputs that may reach the result and no run returns": 110,
	// A helper that calls itself or another forever on some choices.
	"helpers with a run cut": 900,
}
