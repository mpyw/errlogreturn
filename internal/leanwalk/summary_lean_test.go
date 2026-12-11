//go:build leanmodel

package leanwalk

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"sort"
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
// what each rejected rule would say (`MustLog.lean`).
type summaryRules struct {
	// Must is `summaryLogs`: the analyzer's rule.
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
	// Opt is the rule that counts a call of the function itself (`mustLogsOpt_sound`).
	Opt bool `json:"opt"`
}

// summaryAnswer is the model's answer to a summary request.
type summaryAnswer struct {
	WellFormed bool           `json:"wellFormed"`
	Why        string         `json:"why"`
	Forward    bool           `json:"forward"`
	Logs       []summaryRules `json:"logs"`
}

// summaryHelper is one generated helper with the model's answer for it.
type summaryHelper struct {
	name   string
	source string
	ex     extracted
	answer summaryAnswer
	// reported says, for each input, whether the analyzer reported the call in its caller.
	reported []bool
	// calls is set when the helper calls itself.
	calls bool
}

// TestSummaryAgreesWithLean holds the analyzer's summary of what a helper logs to the Lean
// model of it. Each generated helper has a caller for each of its error parameters. The caller
// hands the helper a fresh error, and returns it after the call. The analyzer reports that call
// exactly when the helper's summary says the parameter is logged, so the report is what the
// summary says. The model gets the SSA of the helper and says what `mustLogs` says of each
// parameter. The two must agree on every helper.
//
// ELR_LEAN_SEED picks the programs, and ELR_LEAN_SUMMARIES says how many helpers there are. A
// run of fewer helpers than the default has its floors scaled down with it.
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
	helpers := summaryRun(t, sources)

	failed := 0
	floors := floorCounts{}
	for _, h := range helpers {
		floors.addSummary(h)
		if msg := summaryCompare(h); msg != "" {
			failed++
			if failed <= 5 {
				t.Errorf("%s: %s\n%s", h.name, msg, summaryDescribe(h))
			}
		}
	}
	if failed > 0 {
		t.Errorf("the analyzer and the model disagree on %d of %d helpers", failed, len(helpers))
	}
	floors.checkSummary(t, len(helpers), summaryDefaultPrograms)
	t.Logf("%d helpers, %d disagreements, %v", len(helpers), failed, time.Since(start).Round(time.Millisecond))
}

// summaryRun runs the analyzer on each package, extracts every helper from the SSA, and asks the
// model about each. It fails the test for anything that is not a disagreement.
func summaryRun(t *testing.T, sources []genSummarySource) []*summaryHelper {
	t.Helper()
	texts := make([]string, len(sources))
	for p, src := range sources {
		texts[p] = src.text
	}
	results := leanAnalyze(t, texts)

	var helpers []*summaryHelper
	for p, res := range results {
		helpers = append(helpers, summaryExtract(t, p, sources[p], res)...)
	}

	requests := make([]map[string]any, len(helpers))
	for i, h := range helpers {
		requests[i] = map[string]any{"fn": "summary", "prog": h.ex.prog, "inputs": h.ex.inputs}
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		h := helpers[i]
		if err := json.Unmarshal(raw, &h.answer); err != nil {
			t.Fatalf("%s: the model's answer %s: %v", h.name, raw, err)
		}
		if !h.answer.WellFormed {
			t.Fatalf("%s: the model finds the extracted program malformed: %s\n%s", h.name, h.answer.Why, h.source)
		}
		if !h.answer.Forward {
			t.Fatalf("%s: a helper with a cycle, which the summary of the model does not cover\n%s", h.name, h.source)
		}
		if len(h.answer.Logs) != len(h.ex.inputs) {
			t.Fatalf("%s: the model answered for %d of %d inputs", h.name, len(h.answer.Logs), len(h.ex.inputs))
		}
	}
	return helpers
}

// summaryExtract extracts every helper of one analyzed package and reads, for each input, whether
// the analyzer reported the call in its caller.
func summaryExtract(t *testing.T, p int, src genSummarySource, res *analysistest.Result) []*summaryHelper {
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
	var out []*summaryHelper
	for i, f := range src.funcs {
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
		if len(ex.inputs) != f.params {
			t.Fatalf("gen%d.%s: %d error parameters in the SSA, %d in the source\n%s", p, name, len(ex.inputs), f.params, text)
		}
		h := &summaryHelper{
			name: fmt.Sprintf("gen%d.%s", p, name), source: text, ex: ex,
			reported: make([]bool, f.params),
			calls:    strings.Contains(text, "\t"+name+"("),
		}
		for _, c := range src.callers {
			if c.helper == i {
				h.reported[c.input] = reportedLine[c.line]
			}
		}
		out = append(out, h)
	}
	return out
}

// summaryCompare returns what is wrong when the analyzer reports the call in a caller that the
// model does not, or the other way round, or the empty string.
func summaryCompare(h *summaryHelper) string {
	var wrong []string
	for j, rules := range h.answer.Logs {
		if rules.Must != h.reported[j] {
			wrong = append(wrong, fmt.Sprintf("input %d: the model says logs=%v, the analyzer reports the call=%v", j, rules.Must, h.reported[j]))
		}
	}
	return strings.Join(wrong, "; ")
}

// summaryDescribe prints a helper, the model's program for it, and both answers.
func summaryDescribe(h *summaryHelper) string {
	prog, _ := json.Marshal(h.ex.prog)
	rules, _ := json.Marshal(h.answer.Logs)
	return fmt.Sprintf("source:\n%s\nprogram: %s\nmodel: %s\nanalyzer reports the call for each input: %v\n", h.source, prog, rules, h.reported)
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
}

// addSummary counts the shapes of one helper.
func (f floorCounts) addSummary(h *summaryHelper) {
	if h.calls {
		f["helpers that call themselves"]++
	}
	for j, r := range h.answer.Logs {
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
			f["logs of a recursive helper that the summary leaves out"]++
		}
	}
}

// checkSummary fails the test for each shape under its floor, scaled to the number of helpers the
// run had against the number the floors are written for. It logs every count.
func (f floorCounts) checkSummary(t *testing.T, helpers, forHelpers int) {
	t.Helper()
	names := slices.Sorted(maps.Keys(summaryFloorMins))
	sort.Strings(names)
	for _, name := range names {
		want := max(1, summaryFloorMins[name]*helpers/forHelpers)
		t.Logf("floor: %s: %d (at least %d)", name, f[name], want)
		if f[name] < want {
			t.Errorf("%s: %d, want at least %d: the generator does not write this shape often enough", name, f[name], want)
		}
	}
}
