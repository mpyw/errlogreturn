//go:build leanmodel

package leanwalk

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"
	"testing"
)

// floorMins are the least number of programs, or log calls, of each shape that
// a run of leanDefaultPrograms must have. They are counted from the model's
// answers on the generated programs, so a shape the generator never writes
// fails the test, instead of passing it by not being tried.
var floorMins = map[string]int{
	// A program with a report, and one with log calls and none.
	"programs with a report":             1500,
	"programs with log calls, no report": 700,
	// A merge of three edges resolved on the path, and of four.
	"reports through a merge of 3 or more edges": 1000,
	"reports through a merge of 4 or more edges": 750,
	// Two merges resolved on one path: the chain has three values.
	"reports with a chain of 3 or more values": 330,
	// A merge logged, and returned by identity.
	"reports of a logged merge": 500,
	// A log call that some run logs and returns, and the analyzer leaves
	// silent by design.
	"genuine log calls not reported": 440,
	// A log call that the rejected rule, which expands a merge to its edges,
	// would have reported and the analyzer does not.
	"expanding rule's reports not reported": 230,
	"programs with 2 or more returns":       930,
	"programs with 2 or more log calls":     1350,
	// A break, and a fallthrough, give a merge edges from different depths.
	"programs with a break":       320,
	"programs with a fallthrough": 245,
	// A loop, and a log call that sits in one.
	"programs with a loop":            1100,
	"reports of a log call in a loop": 480,
	// A report whose walk goes round a back edge, and one whose log and
	// return are in one iteration of a loop (`doubleWorld_reported`).
	"reports through a back edge":                              220,
	"reports of a log call in a loop, not through a back edge": 260,
	// A counted loop, a report of a log call in one, and the exits the loop-exit
	// rule leaves out: a log call whose walk skips an exit, one that is reported
	// though the rule dropped an exit, one that is reported with none dropped,
	// and one that stays silent because of it (`retry_reports`).
	"programs with a counted loop":                              700,
	"reports of a log call in a counted loop":                   250,
	"log calls whose walk leaves out a loop exit":               360,
	"reports of a log call that leaves out a loop exit":         20,
	"reports of a log call in a counted loop, no exit left out": 100,
	"silences of the loop-exit rule":                            60,
	// A log call that a rule comparing SSA values alone would report
	// (`naive_unsound`), and the analyzer does not: the walk enters again a
	// block that defines what was logged, and the next iteration's error is
	// a new one (`loopWorld_silent`).
	"silences of the fresh-value rule": 80,
	// A loop that swaps two errors, prev, cur = cur, mk(), and a log call that
	// the rule that read an edge by reference would report and the analyzer
	// does not (`swap_unsound`, #60).
	"programs with a φ-node that reads a φ-node of its own cycle": 130,
	"silences of the rule that reads an edge by reference":        1,
}

// floorMaxs are the most programs of a run of leanDefaultPrograms that the
// test may leave out of the comparison, by the reason.
var floorMaxs = map[string]int{
	string(leanSkipBudget): 40,
}

// floorCounts counts the shapes the programs of a run have.
//
//declscope:shared // lean_test.go counts a run with it
type floorCounts map[string]int

// add counts the shapes of one program.
//
//declscope:shared // lean_test.go adds each program
func (f floorCounts) add(p *leanProgram) {
	if p.skipped != "" {
		f["skipped: "+string(p.skipped)]++
		return
	}
	reported := make(map[[2]int]bool)
	loops := floorLoopBlocks(p)
	if len(p.ex.back) > 0 {
		f["programs with a loop"]++
	}
	for _, r := range p.answer.Reports {
		reported[r.Site] = true
		if loops[r.Site[0]] {
			f["reports of a log call in a loop"]++
			if floorGoesBack(p, r) {
				f["reports through a back edge"]++
			} else {
				f["reports of a log call in a loop, not through a back edge"]++
			}
		}
		if slices.ContainsFunc(r.Arities, func(n int) bool { return n >= 3 }) {
			f["reports through a merge of 3 or more edges"]++
		}
		if slices.ContainsFunc(r.Arities, func(n int) bool { return n >= 4 }) {
			f["reports through a merge of 4 or more edges"]++
		}
		if len(r.Chain) >= 3 {
			f["reports with a chain of 3 or more values"]++
		}
		if r.LoggedPhi {
			f["reports of a logged merge"]++
		}
	}
	switch {
	case len(p.answer.Reports) > 0:
		f["programs with a report"]++
	case len(p.ex.logLine) > 0:
		f["programs with log calls, no report"]++
	}
	for _, s := range p.answer.Genuine {
		if !reported[s] {
			f["genuine log calls not reported"]++
		}
	}
	counted := floorCountedBlocks(p)
	if len(counted) > 0 {
		f["programs with a counted loop"]++
	}
	for _, r := range p.answer.Reports {
		if counted[r.Site[0]] {
			f["reports of a log call in a counted loop"]++
		}
	}
	dropped := make(map[[2]int]bool)
	for _, s := range p.answer.Dropped {
		dropped[s] = true
	}
	for _, r := range p.answer.Reports {
		if counted[r.Site[0]] && !dropped[r.Site] {
			f["reports of a log call in a counted loop, no exit left out"]++
		}
	}
	for _, s := range p.answer.Dropped {
		f["log calls whose walk leaves out a loop exit"]++
		if reported[s] {
			f["reports of a log call that leaves out a loop exit"]++
		}
	}
	for _, s := range p.answer.NoExits {
		if !reported[s] {
			f["silences of the loop-exit rule"]++
		}
	}
	for _, s := range p.answer.Naive {
		if !reported[s] {
			f["silences of the fresh-value rule"]++
		}
	}
	for _, s := range p.answer.Expand {
		if !reported[s] {
			f["expanding rule's reports not reported"]++
		}
	}
	if p.answer.PhiCycle {
		f["programs with a φ-node that reads a φ-node of its own cycle"]++
	}
	for _, s := range p.answer.ByRef {
		if !reported[s] {
			f["silences of the rule that reads an edge by reference"]++
		}
	}
	if len(p.ex.retLine) >= 2 {
		f["programs with 2 or more returns"]++
	}
	if strings.Contains(p.source, "\tbreak\n") {
		f["programs with a break"]++
	}
	if strings.Contains(p.source, "\tfallthrough\n") {
		f["programs with a fallthrough"]++
	}
	if len(p.ex.logLine) >= 2 {
		f["programs with 2 or more log calls"]++
	}
}

// floorReach says, for each block, which blocks it reaches by one edge or more.
func floorReach(p *leanProgram) []map[int]bool {
	blocks := p.ex.prog.Blocks
	succs := func(i int) []int {
		switch t := blocks[i].Term; {
		case t["jump"] != nil:
			return []int{t["jump"].(int)}
		case t["branch"] != nil:
			return t["branch"].([]int)
		}
		return nil
	}
	out := make([]map[int]bool, len(blocks))
	for b := range blocks {
		seen := make(map[int]bool)
		var walk func(i int)
		walk = func(i int) {
			for _, s := range succs(i) {
				if !seen[s] {
					seen[s] = true
					walk(s)
				}
			}
		}
		walk(b)
		out[b] = seen
	}
	return out
}

// floorLoopBlocks says which blocks of the program are on a cycle.
//
//declscope:shared // lean_test.go counts the reports in a loop that a run backs
func floorLoopBlocks(p *leanProgram) map[int]bool {
	out := make(map[int]bool)
	for b, seen := range floorReach(p) {
		out[b] = seen[b]
	}
	return out
}

// floorCountedBlocks says which blocks of the program are on a cycle through a
// block with a counter: the loops that the loop-exit rule reads.
//
//declscope:shared // lean_test.go counts the reports in a counted loop that a run backs
func floorCountedBlocks(p *leanProgram) map[int]bool {
	reach := floorReach(p)
	out := make(map[int]bool)
	for h, blk := range p.ex.prog.Blocks {
		if len(blk.Counters) == 0 {
			continue
		}
		for b := range reach {
			if (b == h || reach[h][b]) && reach[b][h] {
				out[b] = true
			}
		}
	}
	return out
}

// floorGoesBack reports whether the walk of r takes a back edge.
func floorGoesBack(p *leanProgram, r leanReport) bool {
	from := r.Site[0]
	for _, to := range r.Steps {
		if p.ex.back[[2]int{from, to}] {
			return true
		}
		from = to
	}
	return false
}

// check fails the test for each shape under its floor, scaled to the
// number of programs the run had against the number the floors are written
// for. It logs every count.
//
//declscope:shared // lean_test.go checks the counts of a run
func (f floorCounts) check(t *testing.T, programs, forPrograms int) {
	t.Helper()
	var names []string
	for name := range floorMins {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		want := max(1, floorMins[name]*programs/forPrograms)
		t.Logf("floor: %s: %d (at least %d)", name, f[name], want)
		if f[name] < want {
			t.Errorf("%s: %s", name, fmt.Sprintf("%d, want at least %d: the generator does not write this shape often enough", f[name], want))
		}
	}
	for _, name := range slices.Sorted(maps.Keys(floorMaxs)) {
		have := f["skipped: "+name]
		want := max(1, floorMaxs[name]*programs/forPrograms)
		t.Logf("skipped: %s: %d (at most %d)", name, have, want)
		if have > want {
			t.Errorf("%s: %d programs left out of the comparison, want at most %d: the generator writes too many of them", name, have, want)
		}
	}
}

// checkRuns fails the test for each shape of mins under its floor, scaled as check scales. It logs
// every other count.
//
//declscope:shared // the oracle checks in lean_test.go and summary_test.go hold their runs to floors with it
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
