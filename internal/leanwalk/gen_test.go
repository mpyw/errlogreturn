//go:build leanmodel

package leanwalk

import (
	"fmt"
	"math/rand/v2"
	"slices"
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
// may break and continue. It runs on a condition that nothing decides. A counted loop
// runs a counter from a parameter s, which no constant decides, to a constant bound,
// `for i := s; i < 3; i++ { ... }`, tested at the top or at the bottom, and an if in
// its body may test the counter against a constant. That is what the analyzer's
// loop-exit rule reads. The bound is always a constant: the model does not read a
// bound that is handed in (`Loop.lean`).
//
// A helper, which the summary test calls, is a function with no loop whose parameters are
// errors. Its ifs may test a variable against nil, and it may call a helper of its cluster, itself
// included, with variables of its own: those are what the summary reads (`MustLog.lean`,
// `summaryNilEdge`, and `Sys.lean` for the calls). In a cluster with no cycle, a helper calls only
// the helpers before it. A helper may keep the result of a call, `v0 = f2(p0, v1)`, which the
// summary's `flows` reads (`Flows.lean`), in a cluster with a cycle too, where the analyzer finds
// `flows` of the helpers that call each other again until it stops changing.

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
	// genCallFn is a call of a helper of the cluster, `f3(p0, v1)`, which may be the helper
	// itself. Its result is dropped, or, with result set, kept in dst: `v0 = f2(p0, v1)`.
	genCallFn
)

// genCount is the header of a counted loop: a counter i<id> that starts at the
// parameter s<id>, steps by step, and goes on while it op bound.
type genCount struct {
	id    int
	step  int
	op    string
	bound int
}

// genGuard is an if that tests a counter against a constant, `i0 < 2`, or
// something the loop rule cannot read, `i0%2 == 0`.
type genGuard struct {
	id   int
	op   string
	k    int
	hard bool
	// nilName, when it is set, makes the guard a test of that variable against nil:
	// `p0 == nil`, or `p0 != nil` when ne is set.
	nilName string
	ne      bool
}

// genStmt is one statement. dst and src index the variables of the function:
// the parameters, then the locals.
type genStmt struct {
	kind     genKind
	dst, src int
	arms     [][]genStmt
	deflt    bool
	bottom   bool
	// count is the header of a counted loop, nil for a loop on c().
	count *genCount
	// guard is what an if tests, nil for c().
	guard *genGuard
	// callee is the number of the helper that a genCallFn calls, in the package, and args
	// the variables it is handed. result keeps its result in dst.
	callee int
	args   []int
	result bool
}

// genFunc is a function of some error parameters and locals that returns an
// error. Each local is set from locals[i]: a parameter's index, or -1 for a
// call.
type genFunc struct {
	//declscope:shared // summary_test.go checks the extractor reads each parameter
	params int
	locals []int
	body   []genStmt
	// ints is how many int parameters the function takes: s0, s1 and so on, the
	// number each counted loop starts from. A loop has a parameter of its own,
	// so that the comparisons of one loop never decide those of another: the model
	// does not decide a condition from the ones before it (`cond.Known`).
	//
	//declscope:shared // lean_test.go hands the oracle each function's int parameters
	ints int
}

// genVar names variable i of f.
func (f genFunc) genVar(i int) string {
	if i < f.params {
		return fmt.Sprintf("p%d", i)
	}
	return fmt.Sprintf("v%d", i-f.params)
}

// genRunaway reports whether f has a counted loop whose counter steps away from its bound:
// `for i0 := s0; i0 > 1; i0++`. Once it is entered it runs until the counter wraps round, which no
// budget of the oracle reaches, so a claim that only such a run backs is out of the oracle's reach.
//
//declscope:shared // lean_test.go counts a claim on such a function apart, instead of failing it
func (f genFunc) genRunaway() bool { return genRunawayIn(f.body) }

// genRunawayIn reports whether l, or a statement nested in it, is such a loop.
func genRunawayIn(l []genStmt) bool {
	for _, s := range l {
		if c := s.count; c != nil {
			if c.step > 0 && (c.op == ">" || c.op == ">=") || c.step < 0 && (c.op == "<" || c.op == "<=") {
				return true
			}
		}
		if slices.ContainsFunc(s.arms, genRunawayIn) {
			return true
		}
	}
	return false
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
	// counters are the counters in scope, and next is the id of the next one.
	counters []int
	next     int
	// helper is set for the functions of the summary test: no loop, a test against nil, and a
	// call of a helper of the cluster. params is the number of error parameters of the function
	// being generated.
	helper bool
	params int
	// cluster holds the number of error parameters of each helper of the cluster of the function
	// being generated, self its place in it, and base the package's number of the cluster's
	// first helper.
	cluster    []int
	self, base int
	// acyclic is set for a cluster where a helper calls only the helpers before it.
	acyclic bool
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
		f.ints = genCounts(f.body)
		if genPaths(f.body, 1, 0, 0, 0) <= genMaxPaths {
			return f
		}
	}
}

// genFuncOnce generates one function of any size.
func (g *genGen) genFuncOnce() genFunc {
	f := genFunc{params: g.r.IntN(3)}
	if g.helper {
		f.params = g.cluster[g.self]
	}
	g.params = f.params
	g.counters, g.next = nil, 0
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
	if g.helper && g.genPick(25) {
		// A call that every path makes, so that what the callee logs, this helper logs.
		f.body = append([]genStmt{g.genCallStmt()}, f.body...)
	}
	if g.helper && g.calls() && g.genPick(30) {
		// A log of a call result that every path makes, so that a callee that may return an input
		// makes this helper log it, by the may-flow of #62.
		call := g.genResultCall()
		f.body = append([]genStmt{call, {kind: genLog, src: call.dst}}, f.body...)
	}
	if g.helper && g.genPick(35) {
		f.body = append(g.genNilMotif(), f.body...)
	}
	if genEndsList(f.body) {
		return f
	}
	switch {
	case g.helper && g.calls() && g.genPick(40):
		f.body = append(f.body, g.genResultMotif()...)
	case g.helper && g.genPick(30):
		f.body = append(f.body, g.genCallMotif()...)
	case !g.helper && g.genPick(20):
		f.body = append(f.body, g.genRetryMotif()...)
	case !g.helper && g.genPick(22):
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

// genIdentity is the shape of the former phi_identity spec: a φ-node of a shared error and a new one, one of them logged, and one of them returned.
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
//	for c() { w = v; v = mk(); sink(v) }; return w       returns the error before the one it logs
func (g *genGen) genLoopMotif() []genStmt {
	v, w := g.genVarIdx(), g.genVarIdx()
	call := genStmt{kind: genCall, dst: v}
	log := genStmt{kind: genLog, src: v}
	ret := genStmt{kind: genRetVar, src: v}
	var body []genStmt
	if v != w && g.genPick(30) {
		body = []genStmt{{kind: genCopy, dst: w, src: v}, call, log}
		return []genStmt{{kind: genLoop, bottom: g.genPick(35), count: g.genMaybeCount(), arms: [][]genStmt{body}},
			{kind: genRetVar, src: w}}
	}
	switch g.r.IntN(4) {
	case 0:
		body = []genStmt{call}
		if g.genPick(80) {
			body = append(body, log)
		}
		if g.genPick(30) {
			body = append(body, genStmt{kind: genIf, arms: [][]genStmt{{genStmt{kind: genCont}}, nil}})
		}
		return []genStmt{{kind: genLoop, bottom: g.genPick(35), count: g.genMaybeCount(), arms: [][]genStmt{body}}, ret}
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
	return []genStmt{{kind: genLoop, bottom: g.genPick(35), count: g.genMaybeCount(), arms: [][]genStmt{body}},
		{kind: genRetVar, src: w}}
}

// genParam picks a parameter of the function being generated.
func (g *genGen) genParam() int { return g.r.IntN(g.params) }

// genNilGuard is a test of variable v against nil.
func (g *genGen) genNilGuard(v int, ne bool) *genGuard {
	name := fmt.Sprintf("p%d", v)
	if v >= g.params {
		name = fmt.Sprintf("v%d", v-g.params)
	}
	return &genGuard{nilName: name, ne: ne}
}

// genNilMotif is the IfNonNil shape of the former must_log spec, on a parameter: the helper
// returns early on a nil error and logs the others, or logs the error only when it is not
// nil. The test is written either way round, so that the nil side is the first branch or the
// second.
//
//	if p0 == nil { return nil }
//	sink(p0)
//
//	if p0 != nil { sink(p0) }
func (g *genGen) genNilMotif() []genStmt {
	v := g.genParam()
	ne := g.genPick(50)
	if g.genPick(50) {
		out := []genStmt{{kind: genIf, guard: g.genNilGuard(v, ne), arms: [][]genStmt{{{kind: genRetNil}}, nil}}}
		if g.genPick(75) {
			out = append(out, genStmt{kind: genLog, src: v})
		}
		return out
	}
	return []genStmt{{kind: genIf, guard: g.genNilGuard(v, !ne), arms: [][]genStmt{{{kind: genLog, src: v}}, nil}}}
}

// calls reports whether the helper being generated has a helper to call: every helper of a
// cluster with a cycle has, and of one with no cycle, every helper but the first.
func (g *genGen) calls() bool { return !g.acyclic || g.self > 0 }

// genCallStmt is a call of a helper of the cluster, with a variable for each of its parameters.
// In a cluster with no cycle, it calls a helper before this one, and the first helper, which has
// none to call, makes an error instead.
func (g *genGen) genCallStmt() genStmt {
	n := len(g.cluster)
	if g.acyclic {
		n = g.self
	}
	if n == 0 {
		return genStmt{kind: genCall, dst: g.genVarIdx()}
	}
	callee := g.r.IntN(n)
	args := make([]int, g.cluster[callee])
	for i := range args {
		args[i] = g.genVarIdx()
	}
	return genStmt{kind: genCallFn, callee: g.base + callee, args: args}
}

// genResultCall is a call of a helper that keeps its result, `v0 = f2(p0, v1)`, or a call to mk
// for the first helper of a cluster with no cycle, which has no helper to call.
func (g *genGen) genResultCall() genStmt {
	s := g.genCallStmt()
	if s.kind == genCallFn {
		s.result, s.dst = true, g.genVarIdx()
		// A parameter more often than not, so that the result may be an input.
		for i := range s.args {
			if g.genPick(50) {
				s.args[i] = g.genParam()
			}
		}
	}
	return s
}

// genResultMotif keeps the result of a call, and logs it, returns it, or both: what the summary's
// `flows` reads (`flows_sound`), and a log of a result, which the summary's `logs` reads by
// may-flow (`pick_unsound`, #62).
//
//	v0 = f2(p0, v1)
//	sink(v0)
//	return v0
func (g *genGen) genResultMotif() []genStmt {
	call := g.genResultCall()
	out := []genStmt{call}
	if g.genPick(50) {
		out = append(out, genStmt{kind: genLog, src: call.dst})
	}
	ret := call.dst
	if g.genPick(40) {
		ret = g.genVarIdx()
	}
	return append(out, genStmt{kind: genRetVar, src: ret})
}

// genCallMotif is a call of a helper of the cluster, itself or another, and a return. A base
// case that logs and returns may come before the call. A call of itself is the recursion the
// summary leaves out, and of another that calls it back, the mutual
// recursion.
//
//	if c() { sink(p0); return nil }
//	f3(p0, v1)
//	return nil
func (g *genGen) genCallMotif() []genStmt {
	v := g.genVarIdx()
	call := g.genCallStmt()
	if g.genPick(35) {
		return []genStmt{call, {kind: genRetNil}}
	}
	base := []genStmt{{kind: genLog, src: v}, {kind: genRetNil}}
	return []genStmt{{kind: genIf, arms: [][]genStmt{base, nil}}, call, {kind: genRetNil}}
}

// genRetryMotif is the retry loop of the former loop_exit spec: the loop makes an error,
// returns when the call succeeds, and logs the error it does not give up on. A guard
// on the counter decides whether the last attempt logs, so whether the loop can exit
// right after a log. The guard breaks out, or the log sits under it, and it is
// written against a constant near where the counter ends.
//
//	for i0 := s0; i0 < 3; i0++ {
//		v = mk()
//		if c() { return nil }
//		if i0 >= 2 { break }
//		sink(v)
//	}
//	return v
func (g *genGen) genRetryMotif() []genStmt {
	v := g.genVarIdx()
	count := g.genCountHeader()
	g.counters = append(g.counters, count.id)
	defer func() { g.counters = g.counters[:len(g.counters)-1] }()
	body := []genStmt{{kind: genCall, dst: v}}
	log := genStmt{kind: genLog, src: v}
	if g.genPick(60) {
		body = append(body, genStmt{kind: genIf, arms: [][]genStmt{{{kind: genRetNil}}, nil}})
	}
	guard := g.genGuardOn(count.id)
	switch g.r.IntN(4) {
	case 0:
		body = append(body,
			genStmt{kind: genIf, guard: guard, arms: [][]genStmt{{{kind: genBreak}}, nil}}, log)
	case 1:
		body = append(body, genStmt{kind: genIf, guard: guard, arms: [][]genStmt{{log}, nil}})
	case 2:
		body = append(body, genStmt{kind: genIf, guard: guard, arms: [][]genStmt{{log}, {{kind: genBreak}}}})
	default:
		body = append(body, log)
	}
	ret := genStmt{kind: genRetVar, src: v}
	if g.genPick(20) {
		ret.src = g.genVarIdx()
	}
	return []genStmt{{kind: genLoop, bottom: g.genPick(35), count: count, arms: [][]genStmt{body}}, ret}
}

// genCountHeader generates the header of a counted loop. The counter mostly steps toward
// a bound that it reaches: up against < or <=, down against > or >=, or != either way. One
// in ten goes the wrong way, a loop whose last value the rule cannot read.
func (g *genGen) genCountHeader() *genCount {
	c := &genCount{id: g.next, step: 1, bound: g.r.IntN(5)}
	g.next++
	if g.genPick(40) {
		c.step = -1
	}
	ups, downs := []string{"<", "<=", "!="}, []string{">", ">=", "!="}
	if c.step < 0 {
		ups, downs = downs, ups
	}
	if g.genPick(10) {
		c.op = downs[g.r.IntN(2)]
	} else {
		c.op = ups[g.r.IntN(len(ups))]
	}
	return c
}

// genGuardOn generates a test of counter id against a constant, or one the rule cannot read.
func (g *genGen) genGuardOn(id int) *genGuard {
	if g.genPick(12) {
		return &genGuard{id: id, hard: true}
	}
	ops := []string{"<", "<=", ">", ">=", "==", "!="}
	return &genGuard{id: id, op: ops[g.r.IntN(len(ops))], k: g.r.IntN(5)}
}

// genCounts is one more than the greatest id of a counted loop in a list, or 0 when it holds none.
func genCounts(l []genStmt) int {
	n := 0
	for _, s := range l {
		if s.count != nil {
			n = max(n, s.count.id+1)
		}
		for _, a := range s.arms {
			n = max(n, genCounts(a))
		}
	}
	return n
}

// genMaybeCount is the header of a counted loop in a third of the loops that use it.
func (g *genGen) genMaybeCount() *genCount {
	if g.genPick(35) {
		return g.genCountHeader()
	}
	return nil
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
	if g.helper && g.genPick(9) {
		return g.genResultCall()
	}
	if g.helper && g.genPick(9) {
		return g.genCallStmt()
	}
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
			if depth < g.depth && g.loops < 2 && !g.helper {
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
	s := genStmt{kind: genLoop, bottom: g.genPick(35)}
	if g.genPick(45) {
		s.count = g.genCountHeader()
		g.counters = append(g.counters, s.count.id)
		defer func() { g.counters = g.counters[:len(g.counters)-1] }()
	}
	s.arms = [][]genStmt{g.genArm(depth, g.genVarIdx())}
	return s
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
	if len(g.counters) > 0 && g.genPick(30) {
		s.guard = g.genGuardOn(g.counters[g.r.IntN(len(g.counters))])
	}
	if g.helper && g.genPick(30) {
		s.guard = g.genNilGuard(g.genVarIdx(), g.genPick(50))
	}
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
	for i := range f.ints {
		params = append(params, fmt.Sprintf("s%d int", i))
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
		case genCallFn:
			args := make([]string, len(s.args))
			for i, a := range s.args {
				args[i] = f.genVar(a)
			}
			if s.result {
				w.genLine(depth, "%s = f%d(%s)", f.genVar(s.dst), s.callee, strings.Join(args, ", "))
			} else {
				w.genLine(depth, "f%d(%s)", s.callee, strings.Join(args, ", "))
			}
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
			switch {
			case s.count != nil && s.bottom:
				w.genLine(depth, "for i%d := s%d; ; %s {", s.count.id, s.count.id, s.count.genPost())
				w.genStmts(f, depth+1, s.arms[0])
				w.genLine(depth+1, "if i%d %s %d { break }", s.count.id, genNegate(s.count.op), s.count.bound)
			case s.count != nil:
				w.genLine(depth, "for i%d := s%d; i%d %s %d; %s {", s.count.id, s.count.id, s.count.id, s.count.op, s.count.bound, s.count.genPost())
				w.genStmts(f, depth+1, s.arms[0])
			case s.bottom:
				w.genLine(depth, "for {")
				w.genStmts(f, depth+1, s.arms[0])
				w.genLine(depth+1, "if c() { break }")
			default:
				w.genLine(depth, "for c() {")
				w.genStmts(f, depth+1, s.arms[0])
			}
			w.genLine(depth, "}")
		case genIf:
			w.genLine(depth, "if %s {", s.guard.genText())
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

// genPost is the post statement of a counted loop.
func (c *genCount) genPost() string {
	if c.step < 0 {
		return fmt.Sprintf("i%d--", c.id)
	}
	return fmt.Sprintf("i%d++", c.id)
}

// genNegate is the comparison that holds when op does not.
func genNegate(op string) string {
	return map[string]string{"<": ">=", "<=": ">", ">": "<=", ">=": "<", "!=": "==", "==": "!="}[op]
}

// genText is the condition of an if: a fresh call to c, or a test of a counter.
func (g *genGuard) genText() string {
	switch {
	case g == nil:
		return "c()"
	case g.nilName != "":
		if g.ne {
			return g.nilName + " != nil"
		}
		return g.nilName + " == nil"
	case g.hard:
		return fmt.Sprintf("i%d%%2 == 0", g.id)
	}
	return fmt.Sprintf("i%d %s %d", g.id, g.op, g.k)
}

// genHeader is the top of every generated package. sink is the logger, mk
// makes a fresh error, and c is a condition that nothing can decide.
//
//declscope:shared // oracle_test.go blanks it out of each package it runs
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

// genCaller is a function that hands each error parameter of a helper a fresh error, calls the
// helper, and returns the error of parameter input. The analyzer reports the call exactly when
// the helper's summary says it logs that parameter, so the report is what the summary test reads.
//
//declscope:shared // summary_test.go reads the call of each
type genCaller struct {
	helper, input int
	// line is the line of the call to the helper.
	line int
}

// genCluster is a few helpers of a package, from first, that call each other and no others.
//
//declscope:shared // summary_test.go asks the model about each cluster as one system
type genCluster struct {
	first, size int
}

// genSummarySource is a package of helpers, f0, f1 and so on, in clusters, and a caller of each
// input of each.
//
//declscope:shared // summary_test.go runs the analyzer on it
type genSummarySource struct {
	text        string
	funcs       []genFunc
	first, last []int
	callers     []genCaller
	// flowCallers log the result of the helper, and return one of its parameters: the line is the
	// log call's.
	flowCallers []genCaller
	clusters    []genCluster
}

// genSummaryPackage generates a package of n helpers.
//
//declscope:shared // summary_test.go generates each package with it
func genSummaryPackage(r *rand.Rand, n int) genSummarySource {
	g := &genGen{r: r, helper: true}
	w := &genWriter{lines: strings.Split(strings.TrimRight(genHeader, "\n"), "\n")}
	var src genSummarySource
	for len(src.funcs) < n {
		size := min(n-len(src.funcs), []int{1, 1, 1, 2, 2, 2, 3, 3, 4}[r.IntN(9)])
		g.base = len(src.funcs)
		g.acyclic = r.IntN(100) < 30
		g.cluster = make([]int, size)
		for i := range g.cluster {
			g.cluster[i] = max(1, r.IntN(3))
		}
		src.clusters = append(src.clusters, genCluster{first: g.base, size: size})
		for i := range size {
			g.self = i
			f := g.genFunc()
			w.genLine(0, "")
			src.first = append(src.first, len(w.lines)+1)
			w.genRender(fmt.Sprintf("f%d", g.base+i), f)
			src.last = append(src.last, len(w.lines))
			src.funcs = append(src.funcs, f)
		}
	}
	for i, f := range src.funcs {
		for j := range f.params {
			w.genLine(0, "")
			line := w.genCaller(fmt.Sprintf("call%d_%d", i, j), fmt.Sprintf("f%d", i), f, j)
			src.callers = append(src.callers, genCaller{helper: i, input: j, line: line})
			w.genLine(0, "")
			line = w.genFlowCaller(fmt.Sprintf("flow%d_%d", i, j), fmt.Sprintf("f%d", i), f, j)
			src.flowCallers = append(src.flowCallers, genCaller{helper: i, input: j, line: line})
		}
	}
	src.text = strings.Join(w.lines, "\n") + "\n"
	return src
}

// genCaller writes the caller of helper for its parameter input, and returns the line of the call.
func (w *genWriter) genCaller(name, helper string, f genFunc, input int) int {
	w.genLine(0, "func %s() error {", name)
	var args []string
	for i := range f.params {
		w.genLine(1, "a%d := mk()", i)
		args = append(args, fmt.Sprintf("a%d", i))
	}
	line := w.genLine(1, "%s(%s)", helper, strings.Join(args, ", "))
	w.genLine(1, "return a%d", input)
	w.genLine(0, "}")
	return line
}

// genFlowCaller writes the caller of helper that logs its result and returns the error of
// parameter input, and returns the line of the log call. The analyzer reports that log call exactly
// when the helper's summary says the parameter may reach the result (`flows`), since the walk reads
// the result through it.
func (w *genWriter) genFlowCaller(name, helper string, f genFunc, input int) int {
	w.genLine(0, "func %s() error {", name)
	var args []string
	for i := range f.params {
		w.genLine(1, "a%d := mk()", i)
		args = append(args, fmt.Sprintf("a%d", i))
	}
	w.genLine(1, "r := %s(%s)", helper, strings.Join(args, ", "))
	line := w.genLine(1, "sink(r)")
	w.genLine(1, "return a%d", input)
	w.genLine(0, "}")
	return line
}
