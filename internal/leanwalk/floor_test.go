//go:build leanmodel

package leanwalk

import (
	"fmt"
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
	"programs with a report":             600,
	"programs with log calls, no report": 250,
	// A merge of three edges resolved on the path, and of four.
	"reports through a merge of 3 or more edges": 700,
	"reports through a merge of 4 or more edges": 600,
	// Two merges resolved on one path: the chain has three values.
	"reports with a chain of 3 or more values": 280,
	// A merge logged, and returned by identity.
	"reports of a logged merge": 300,
	// A log call that some run logs and returns, and the analyzer leaves
	// silent by design.
	"genuine log calls not reported": 270,
	// A log call that the rejected rule, which expands a merge to its edges,
	// would have reported and the analyzer does not.
	"expanding rule's reports not reported": 100,
	"programs with 2 or more returns":       400,
	"programs with 2 or more log calls":     600,
	// A break, and a fallthrough, give a merge edges from different depths.
	"programs with a break":       200,
	"programs with a fallthrough": 150,
}

// floorCounts counts the shapes the programs of a run have.
//
//declscope:shared // lean_test.go counts a run with it
type floorCounts map[string]int

// add counts the shapes of one program.
//
//declscope:shared // lean_test.go adds each program
func (f floorCounts) add(p *leanProgram) {
	reported := make(map[[2]int]bool)
	for _, r := range p.answer.Reports {
		reported[r.Site] = true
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
	for _, s := range p.answer.Expand {
		if !reported[s] {
			f["expanding rule's reports not reported"]++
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
}
