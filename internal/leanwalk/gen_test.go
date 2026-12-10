//go:build leanmodel

package leanwalk

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// The generator of random structured Go functions. A function is a tree of
// statements: the calls, copies and log calls of a straight line, branches
// that merge again, and returns. The tree is rendered as Go source, and Go's
// own SSA builder turns that into the program the Lean model is run on, so the
// generator knows nothing about blocks or φ-nodes.
//
// Every condition is a fresh call to c, so no two branches are correlated and
// the analyzer decides none. Every error variable is set from a call or a
// parameter before its first use, so no φ-node has a nil operand. There are no
// gotos, defers or closures. A break and a fallthrough give a merge edges from
// blocks that are not at the same depth.
//
// A loop is `for c() { ... }`, or `for { ...; if c() { break } }`, and its body
// may break and continue. It runs on a condition that nothing decides, so the
// analyzer's loop-exit rule, which reads a counter, has nothing to read: that is
// the slice of the model after this one.

// genKind says which statement a genStmt is.
type genKind int

const (
	// genCall is `dst = mk()`.
	genCall genKind = iota
	// genCopy is `dst = src`.
	genCopy
	// genLog is `sink(src)`.
	genLog
	// genIf is an if. arms[0] is the body, and arms[1], when it is not empty,
	// is the else.
	genIf
	// genSwitch is a tagless switch with one case per arm, and a default for
	// the last arm when deflt is set.
	genSwitch
	// genRetVar is `return src`.
	genRetVar
	// genRetNil is `return nil`.
	genRetNil
	// genBreak is `break`, which leaves the innermost switch.
	genBreak
	// genFall is `fallthrough`, which runs the body of the next arm.
	genFall
	// genLoop is `for c() { arms[0] }`, or, with bottom set,
	// `for { arms[0]; if c() { break } }`.
	genLoop
	// genCont is `continue`, which goes back to the top of the innermost loop.
	genCont
)

// genStmt is one statement. dst and src index the variables of the function:
// the parameters, then the locals.
type genStmt struct {
	kind     genKind
	dst, src int
	arms     [][]genStmt
	deflt    bool
	bottom   bool
}

// genFunc is a function of some error parameters and locals that returns an
// error. Each local is set from locals[i]: a parameter's index, or -1 for a
// call.
type genFunc struct {
	params int
	locals []int
	body   []genStmt
}

// genVar names variable i of f.
func (f genFunc) genVar(i int) string {
	if i < f.params {
		return fmt.Sprintf("p%d", i)
	}
	return fmt.Sprintf("v%d", i-f.params)
}

// genMaxPaths bounds the runs of a generated function. The model walks every
// path, so this keeps its time in check. It also keeps the analyzer clear of
// checkMaxSteps in internal/check.go, which the model does not have: past it
// the analyzer walks each block once and can miss a report that the model gives.
const genMaxPaths = 256

// genGen holds the random source of one package, and the size of the function
// being generated.
type genGen struct {
	r *rand.Rand
	// vars is the number of variables of the function.
	vars int
	// switches is how many switches the statement being generated sits in, and
	// loops how many loops.
	switches, loops int
	// top is the most statements the function body gets before its motif or
	// its final return, and arm is the most an arm gets. depth is how deep
	// branches nest.
	top, arm, depth int
}

// genPick returns true with probability n in 100.
func (g *genGen) genPick(n int) bool { return g.r.IntN(100) < n }

// genVarIdx picks a variable.
func (g *genGen) genVarIdx() int { return g.r.IntN(g.vars) }

// genOther picks a variable that is not v, when there is one.
func (g *genGen) genOther(v int) int {
	if g.vars == 1 {
		return v
	}
	o := g.r.IntN(g.vars - 1)
	if o >= v {
		o++
	}
	return o
}

// genFunc generates one function. A function with too many runs is generated
// again.
func (g *genGen) genFunc() genFunc {
	for {
		f := g.genFuncOnce()
		if genPaths(f.body, 1, 0, 0, 0) <= genMaxPaths {
			return f
		}
	}
}

// genFuncOnce generates one function of any size.
func (g *genGen) genFuncOnce() genFunc {
	f := genFunc{params: g.r.IntN(3)}
	nlocals := 1 + g.r.IntN(3)
	for range nlocals {
		if f.params > 0 && g.genPick(40) {
			f.locals = append(f.locals, g.r.IntN(f.params))
		} else {
			f.locals = append(f.locals, -1)
		}
	}
	g.vars = f.params + nlocals
	// Most functions are small, so that a disagreement is easy to read, and
	// a few are large, so that paths cross and merge many times.
	switch n := g.r.IntN(100); {
	case n < 20:
		g.top, g.arm, g.depth = 2, 2, 1
	case n < 55:
		g.top, g.arm, g.depth = 4, 2, 2
	case n < 85:
		g.top, g.arm, g.depth = 6, 3, 3
	default:
		g.top, g.arm, g.depth = 9, 3, 3
	}
	f.body = g.genList(0, g.r.IntN(g.top))
	if genEndsList(f.body) {
		return f
	}
	switch {
	case g.genPick(22):
		f.body = append(f.body, g.genLoopMotif()...)
	case g.vars > 1 && g.genPick(18):
		f.body = append(f.body, g.genIdentity()...)
	case g.vars > 1 && g.genPick(12):
		f.body = append(f.body, g.genWide()...)
	default:
		f.body = append(f.body, g.genList(0, 1+g.r.IntN(g.top))...)
		if !genEndsList(f.body) {
			f.body = append(f.body, genStmt{kind: genRetVar, src: g.genVarIdx()})
		}
	}
	return f
}

// genIdentity is the shape of the former phi_identity spec (`identity_misses` in proof/ErrLogReturn/Phi.lean): a φ-node of a shared
// error and a new one, one of them logged, and one of them returned.
//
//	err := shared
//	if c() { err = mk() }
//	sink(err)
//	return shared
func (g *genGen) genIdentity() []genStmt {
	shared := g.genVarIdx()
	err := g.genOther(shared)
	body := []genStmt{{kind: genCopy, dst: err, src: shared}}
	then := []genStmt{{kind: genCall, dst: err}}
	body = append(body, genStmt{kind: genIf, arms: [][]genStmt{then, nil}})
	logged, returned := err, shared
	if g.genPick(35) {
		logged = shared
	}
	if g.genPick(35) {
		returned = err
	}
	return append(body,
		genStmt{kind: genLog, src: logged},
		genStmt{kind: genRetVar, src: returned})
}

// genLoopMotif is a loop of the shapes of the former fresh_value specs. What the loop
// makes, the body logs, returns, or hands to the return after the loop, and a call in a
// loop runs again in the next iteration.
//
//	for c() { v = mk(); sink(v) }                        a log, and the loop exits
//	for c() { v = mk(); if c() { sink(v) } else { return v } }
//	                                                     logs in one iteration, returns in the next
//	for c() { v = mk(); sink(v); if c() { return v } }   logs and returns in one
func (g *genGen) genLoopMotif() []genStmt {
	v, w := g.genVarIdx(), g.genVarIdx()
	call := genStmt{kind: genCall, dst: v}
	log := genStmt{kind: genLog, src: v}
	ret := genStmt{kind: genRetVar, src: v}
	var body []genStmt
	switch g.r.IntN(4) {
	case 0:
		body = []genStmt{call}
		if g.genPick(80) {
			body = append(body, log)
		}
		if g.genPick(30) {
			body = append(body, genStmt{kind: genIf, arms: [][]genStmt{{genStmt{kind: genCont}}, nil}})
		}
		return []genStmt{{kind: genLoop, bottom: g.genPick(35), arms: [][]genStmt{body}}, ret}
	case 1:
		body = []genStmt{call, {kind: genIf, arms: [][]genStmt{{log}, {ret}}}}
	case 2:
		body = []genStmt{call, log, {kind: genIf, arms: [][]genStmt{{ret}, nil}}}
	default:
		// The log is of a value the loop does not make.
		body = []genStmt{{kind: genLog, src: g.genOther(v)}, call}
		if g.genPick(50) {
			body = append(body, genStmt{kind: genIf, arms: [][]genStmt{{ret}, nil}})
		}
	}
	return []genStmt{{kind: genLoop, bottom: g.genPick(35), arms: [][]genStmt{body}},
		{kind: genRetVar, src: w}}
}

// genWide logs a value, and then merges many edges, one of which holds it,
// into a variable that is returned.
//
//	sink(v)
//	switch { case c(): w = v; case c(): w = mk(); ... }
//	return w
func (g *genGen) genWide() []genStmt {
	logged := g.genVarIdx()
	merged := g.genOther(logged)
	body := []genStmt{{kind: genLog, src: logged}}
	if g.genPick(50) {
		body = append(body, genStmt{kind: genCall, dst: merged})
	}
	arms := make([][]genStmt, 2+g.r.IntN(4))
	for i := range arms {
		switch g.r.IntN(4) {
		case 0:
			arms[i] = []genStmt{{kind: genCopy, dst: merged, src: logged}}
		case 1:
			arms[i] = []genStmt{{kind: genCall, dst: merged}}
		case 2:
			arms[i] = []genStmt{g.genNested(merged, logged)}
		}
	}
	body = append(body, genStmt{kind: genSwitch, arms: arms, deflt: g.genPick(60)})
	return append(body, genStmt{kind: genRetVar, src: merged})
}

// genNested is an if that assigns merged in each of its arms, from logged or
// from a call.
func (g *genGen) genNested(merged, logged int) genStmt {
	arm := func() []genStmt {
		if g.genPick(50) {
			return []genStmt{{kind: genCopy, dst: merged, src: logged}}
		}
		return []genStmt{{kind: genCall, dst: merged}}
	}
	return genStmt{kind: genIf, arms: [][]genStmt{arm(), arm()}}
}

// genList generates up to n statements at the given nesting depth. A list ends
// at a statement that returns on every path.
func (g *genGen) genList(depth, n int) []genStmt {
	var out []genStmt
	for range n {
		s := g.genStmt(depth)
		out = append(out, s)
		if genStops(s) {
			break
		}
	}
	return out
}

// genStmt generates one statement. A branch nests to g.depth.
func (g *genGen) genStmt(depth int) genStmt {
	for {
		switch n := g.r.IntN(100); {
		case n < 16:
			return genStmt{kind: genCall, dst: g.genVarIdx()}
		case n < 28:
			dst := g.genVarIdx()
			if g.vars == 1 {
				return genStmt{kind: genCall, dst: dst}
			}
			return genStmt{kind: genCopy, dst: dst, src: g.genOther(dst)}
		case n < 50:
			return genStmt{kind: genLog, src: g.genVarIdx()}
		case n < 64:
			if depth < g.depth {
				return g.genIf(depth)
			}
		case n < 76:
			if depth < g.depth {
				return g.genSwitch(depth)
			}
		case n < 85:
			if depth < g.depth && g.loops < 2 {
				return g.genLoop(depth)
			}
		case n < 89:
			if depth > 0 {
				return genStmt{kind: genRetVar, src: g.genVarIdx()}
			}
		case n < 92:
			if depth > 0 {
				return genStmt{kind: genRetNil}
			}
		case n < 96:
			if g.switches+g.loops > 0 {
				return genStmt{kind: genBreak}
			}
		default:
			if g.loops > 0 {
				return genStmt{kind: genCont}
			}
		}
	}
}

// genLoop generates a loop, tested at the top or at the bottom.
func (g *genGen) genLoop(depth int) genStmt {
	g.loops++
	defer func() { g.loops-- }()
	return genStmt{kind: genLoop, bottom: g.genPick(35),
		arms: [][]genStmt{g.genArm(depth, g.genVarIdx())}}
}

// genArm generates the body of one arm, which often assigns target first, so
// that the merge after the branch joins different values.
func (g *genGen) genArm(depth, target int) []genStmt {
	var arm []genStmt
	if g.genPick(55) {
		if g.vars == 1 || g.genPick(50) {
			arm = append(arm, genStmt{kind: genCall, dst: target})
		} else {
			arm = append(arm, genStmt{kind: genCopy, dst: target, src: g.genOther(target)})
		}
	}
	return append(arm, g.genList(depth+1, g.r.IntN(g.arm+1))...)
}

// genIf generates an if, with an else half the time.
func (g *genGen) genIf(depth int) genStmt {
	target := g.genVarIdx()
	s := genStmt{kind: genIf, arms: [][]genStmt{g.genArm(depth, target), nil}}
	if g.genPick(55) {
		s.arms[1] = g.genArm(depth, target)
	}
	return s
}

// genSwitch generates a switch of two to five arms.
func (g *genGen) genSwitch(depth int) genStmt {
	target := g.genVarIdx()
	s := genStmt{kind: genSwitch, deflt: g.genPick(65)}
	n := 2 + g.r.IntN(4)
	if !s.deflt && n == 2 && g.genPick(50) {
		n = 1
	}
	g.switches++
	for i := range n {
		arm := g.genArm(depth, target)
		if i < n-1 && !genStopsList(arm) && g.genPick(10) {
			arm = append(arm, genStmt{kind: genFall})
		}
		s.arms = append(s.arms, arm)
	}
	g.switches--
	return s
}

// genEnds reports whether s returns on every path. A switch with a break
// does not: the break leaves it.
func genEnds(s genStmt) bool {
	switch s.kind {
	case genRetVar, genRetNil:
		return true
	case genIf:
		return genEndsList(s.arms[0]) && genEndsList(s.arms[1])
	case genSwitch:
		if !s.deflt {
			return false
		}
		for _, a := range s.arms {
			if !genEndsList(a) || genBreaks(a) {
				return false
			}
		}
		return true
	}
	return false
}

// genEndsList reports whether a list returns on every path.
func genEndsList(l []genStmt) bool {
	return len(l) > 0 && genEnds(l[len(l)-1])
}

// genStops reports whether no statement after s in its list can run: s
// returns, breaks, falls through, or is an if whose arms all do.
func genStops(s genStmt) bool {
	switch s.kind {
	case genRetVar, genRetNil, genBreak, genFall, genCont:
		return true
	case genIf:
		return genStopsList(s.arms[0]) && genStopsList(s.arms[1])
	}
	return genEnds(s)
}

// genStopsList reports whether no statement can run after the end of a list.
func genStopsList(l []genStmt) bool {
	return len(l) > 0 && genStops(l[len(l)-1])
}

// genBreaks reports whether a break in l leaves the switch that l is an arm
// of. A break in a switch nested in l leaves that one.
func genBreaks(l []genStmt) bool {
	for _, s := range l {
		switch s.kind {
		case genBreak:
			return true
		case genIf:
			if genBreaks(s.arms[0]) || genBreaks(s.arms[1]) {
				return true
			}
		}
	}
	return false
}

// genPaths counts the paths of the statements to the end of the function. rest
// is how many paths the rest of the function has after the list, brk after the
// switch or loop the list is in, fall from the next arm of that switch, and cont
// from the top of that loop. A loop counts as run once: the model's walk takes a
// block once, but it can leave a loop and come back to it by any path, so the
// count of a loop's body is doubled.
func genPaths(l []genStmt, rest, brk, fall, cont int) int {
	if len(l) == 0 {
		return rest
	}
	s, tail := l[0], l[1:]
	switch s.kind {
	case genRetVar, genRetNil:
		return 1
	case genBreak:
		return brk
	case genFall:
		return fall
	case genCont:
		return cont
	case genIf:
		after := genPaths(tail, rest, brk, fall, cont)
		return genPaths(s.arms[0], after, brk, fall, cont) + genPaths(s.arms[1], after, brk, fall, cont)
	case genLoop:
		after := genPaths(tail, rest, brk, fall, cont)
		body := 2 * genPaths(s.arms[0], after, after, 0, after)
		if s.bottom {
			return body
		}
		return after + body
	case genSwitch:
		after := genPaths(tail, rest, brk, fall, cont)
		n := 0
		if !s.deflt {
			n = after
		}
		next := 0
		for i := len(s.arms) - 1; i >= 0; i-- {
			next = genPaths(s.arms[i], after, after, next, cont)
			n += next
		}
		return n
	}
	return genPaths(tail, rest, brk, fall, cont)
}

// genWriter is Go source being written, one line at a time.
type genWriter struct {
	lines []string
}

// genLine appends a line, indented by depth tabs, and returns its number.
func (w *genWriter) genLine(depth int, format string, args ...any) int {
	w.lines = append(w.lines, strings.Repeat("\t", depth)+fmt.Sprintf(format, args...))
	return len(w.lines)
}

// genRender writes f as the function name.
func (w *genWriter) genRender(name string, f genFunc) {
	var params []string
	for i := range f.params {
		params = append(params, f.genVar(i)+" error")
	}
	w.genLine(0, "func %s(%s) error {", name, strings.Join(params, ", "))
	for i, from := range f.locals {
		if from < 0 {
			w.genLine(1, "%s := mk()", f.genVar(f.params+i))
		} else {
			w.genLine(1, "%s := %s", f.genVar(f.params+i), f.genVar(from))
		}
	}
	for i := range f.locals {
		w.genLine(1, "_ = %s", f.genVar(f.params+i))
	}
	w.genStmts(f, 1, f.body)
	w.genLine(0, "}")
}

// genStmts writes statements at depth.
func (w *genWriter) genStmts(f genFunc, depth int, l []genStmt) {
	for _, s := range l {
		switch s.kind {
		case genCall:
			w.genLine(depth, "%s = mk()", f.genVar(s.dst))
		case genCopy:
			w.genLine(depth, "%s = %s", f.genVar(s.dst), f.genVar(s.src))
		case genLog:
			w.genLine(depth, "sink(%s)", f.genVar(s.src))
		case genRetVar:
			w.genLine(depth, "return %s", f.genVar(s.src))
		case genRetNil:
			w.genLine(depth, "return nil")
		case genBreak:
			w.genLine(depth, "break")
		case genFall:
			w.genLine(depth, "fallthrough")
		case genCont:
			w.genLine(depth, "continue")
		case genLoop:
			if s.bottom {
				w.genLine(depth, "for {")
				w.genStmts(f, depth+1, s.arms[0])
				w.genLine(depth+1, "if c() { break }")
			} else {
				w.genLine(depth, "for c() {")
				w.genStmts(f, depth+1, s.arms[0])
			}
			w.genLine(depth, "}")
		case genIf:
			w.genLine(depth, "if c() {")
			w.genStmts(f, depth+1, s.arms[0])
			if len(s.arms[1]) > 0 {
				w.genLine(depth, "} else {")
				w.genStmts(f, depth+1, s.arms[1])
			}
			w.genLine(depth, "}")
		case genSwitch:
			w.genLine(depth, "switch {")
			for i, a := range s.arms {
				if s.deflt && i == len(s.arms)-1 {
					w.genLine(depth, "default:")
				} else {
					w.genLine(depth, "case c():")
				}
				w.genStmts(f, depth+1, a)
			}
			w.genLine(depth, "}")
		}
	}
}

// genHeader is the top of every generated package. sink is the logger, mk
// makes a fresh error, and c is a condition that nothing can decide.
const genHeader = `package gen

//errlogreturn:sink
func sink(err error) {}

type genErr struct{ n int }

func (genErr) Error() string { return "error" }

var genN int

func mk() error {
	genN++
	return genErr{genN}
}

func c() bool {
	genN++
	return genN%3 == 0
}
`

// genSource is a generated package.
//
//declscope:shared // lean_test.go runs the analyzer on it
type genSource struct {
	// text is the source of the package.
	text string
	// funcs are the generated functions, named f0, f1 and so on.
	funcs []genFunc
	// first and last are the first and last lines of each function.
	first, last []int
}

// genPackage generates a package of n functions.
//
//declscope:shared // lean_test.go generates each package with it
func genPackage(r *rand.Rand, n int) genSource {
	g := &genGen{r: r}
	w := &genWriter{lines: strings.Split(strings.TrimRight(genHeader, "\n"), "\n")}
	var src genSource
	for i := range n {
		f := g.genFunc()
		w.genLine(0, "")
		src.first = append(src.first, len(w.lines)+1)
		w.genRender(fmt.Sprintf("f%d", i), f)
		src.last = append(src.last, len(w.lines))
		src.funcs = append(src.funcs, f)
	}
	src.text = strings.Join(w.lines, "\n") + "\n"
	return src
}
