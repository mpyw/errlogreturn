package loop

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/cond"
)

// Exits lists the loop exits the walk from a log in block b does not
// take. A loop ends by a test of its counter, and each test ends it at one
// value of the counter. The exit is taken right after a log only when the log
// runs in that iteration. So an exit is kept when its value is the last one
// on which the log can run, and every branch that decides the log leads to it
// there. Every other exit of a counted loop is dropped. A retry loop that
// breaks before logging its last attempt never exits right after a log.
//
// proof/ErrLogReturn/Loop.lean ports this for a counter that steps by 1 or -1
// against constant bounds, and TestRetryLoopMatchesRuns checks it against runs of
// a table of retry loops. A bound that is handed in, farHolds, and a counter kept in memory (cells) are not in
// the port.
func Exits(b *ssa.BasicBlock) map[[2]*ssa.BasicBlock]bool {
	out := make(map[[2]*ssa.BasicBlock]bool)
	for h := b; h != nil; h = h.Idom() {
		body := body(h)
		if !body[b] {
			continue
		}
		for _, in := range h.Instrs {
			phi, ok := in.(*ssa.Phi)
			if !ok {
				break
			}
			lc, ok := counterOf(h, b, phi, body)
			if !ok {
				continue
			}
			// A loop with one test ends only by it, on whatever value. A
			// log that no branch on the counter decides runs on that one.
			reads := func(c ssa.Value) bool {
				return Uses(c, phi, make(map[ssa.Value]bool)) || otherCounter(h, phi, c, body)
			}
			if len(lc.tests) == 1 && !readsCounter(h, b, lc.isTest, reads) {
				continue
			}
			for _, t := range lc.tests {
				if !lc.known || t.at.off != lc.last.off || !logsAt(h, b, phi, lc, body) {
					out[t.exit] = true
				}
			}
		}
		// A counter a closure captures is kept in memory, where the rule
		// cannot read its steps. Its exits are dropped as an unreadable
		// counter's are, except the one test of a loop that no guard on the
		// counter decides.
		for _, cell := range cells(h, body) {
			reads := func(c ssa.Value) bool {
				return loads(c, cell) || otherCounter(h, nil, c, body)
			}
			isTest := make(map[*ssa.BasicBlock]bool)
			var exits [][2]*ssa.BasicBlock
			for _, p := range h.Parent().Blocks {
				if cmp, exit, _, ok := exitOf(p, body); ok && loads(cmp, cell) {
					isTest[p] = true
					exits = append(exits, exit)
				}
			}
			if len(exits) == 1 && !readsCounter(h, b, isTest, reads) {
				continue
			}
			for _, e := range exits {
				out[e] = true
			}
		}
	}
	return out
}

// cells lists the numeric locals the loop headed by h writes: where a
// counter a closure captures is kept. Since Go 1.22 each iteration has its
// own copy, and the head holds a φ-node of the copies. A local declared
// before the loop is one cell, which the body stores into or hands to a
// closure.
func cells(h *ssa.BasicBlock, body map[*ssa.BasicBlock]bool) []ssa.Value {
	// v is an Alloc, or a φ-node of Allocs, so its type is always a pointer.
	numeric := func(v ssa.Value) bool {
		bt, ok := v.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Basic)
		return ok && bt.Info()&types.IsNumeric != 0
	}
	var out []ssa.Value
	for _, in := range h.Instrs {
		phi, ok := in.(*ssa.Phi)
		if !ok {
			break
		}
		copies := !slices.ContainsFunc(phi.Edges, func(e ssa.Value) bool {
			_, isAlloc := e.(*ssa.Alloc)
			return !isAlloc
		})
		if copies && numeric(phi) {
			out = append(out, phi)
		}
	}
	seen := make(map[ssa.Value]bool)
	for _, p := range h.Parent().Blocks {
		if !body[p] {
			continue
		}
		for _, in := range p.Instrs {
			var addrs []ssa.Value
			switch x := in.(type) {
			case *ssa.Store:
				addrs = []ssa.Value{x.Addr}
			case *ssa.MakeClosure:
				addrs = x.Bindings
			}
			for _, a := range addrs {
				if al, ok := a.(*ssa.Alloc); ok && !body[al.Block()] && numeric(al) && !seen[al] {
					seen[al] = true
					out = append(out, al)
				}
			}
		}
	}
	return out
}

// loads reports whether v is computed from a load of cell.
func loads(v, cell ssa.Value) bool {
	return reaches(v, func(x ssa.Value) bool {
		u, ok := x.(*ssa.UnOp)
		return ok && u.Op == token.MUL && u.X == cell
	}, make(map[ssa.Value]bool))
}

// exitOf reads the block p as a test that may end the loop whose blocks
// are body: a branch inside the loop on a comparison, with one edge out of
// it. stay says whether the loop goes on when the comparison holds.
func exitOf(p *ssa.BasicBlock, body map[*ssa.BasicBlock]bool) (cmp *ssa.BinOp, exit [2]*ssa.BasicBlock, stay, ok bool) {
	if !body[p] {
		return nil, exit, false, false
	}
	iff, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
	if !ok || p.Succs[0] == p.Succs[1] || body[p.Succs[0]] == body[p.Succs[1]] {
		return nil, exit, false, false
	}
	if cmp, ok = iff.Cond.(*ssa.BinOp); !ok {
		return nil, exit, false, false
	}
	stay = body[p.Succs[0]]
	exit = [2]*ssa.BasicBlock{p, p.Succs[1]}
	if !stay {
		exit[1] = p.Succs[0]
	}
	return cmp, exit, stay, true
}

// body lists the blocks of the loop headed by h: those h dominates that
// lead back to it. It is empty when h heads no loop.
func body(h *ssa.BasicBlock) map[*ssa.BasicBlock]bool {
	body := make(map[*ssa.BasicBlock]bool)
	var stack []*ssa.BasicBlock
	for _, p := range h.Preds {
		if h.Dominates(p) && !body[p] {
			body[p] = true
			stack = append(stack, p)
		}
	}
	for len(stack) > 0 {
		x := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if x == h {
			continue
		}
		for _, p := range x.Preds {
			if h.Dominates(p) && !body[p] {
				body[p] = true
				stack = append(stack, p)
			}
		}
	}
	if len(body) > 0 {
		body[h] = true
	}
	return body
}

// readsCounter reports whether a branch inside the loop headed by h,
// other than the loop's own tests isTest, reads a counter of the loop to
// decide the log block b. reads says whether a condition reads one.
func readsCounter(h, b *ssa.BasicBlock, isTest map[*ssa.BasicBlock]bool, reads func(ssa.Value) bool) bool {
	for d := b; d != nil && d != h; d = d.Idom() {
		if len(d.Preds) != 1 {
			continue
		}
		p := d.Preds[0]
		iff, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
		if !ok || isTest[p] || !h.Dominates(p) || p.Succs[0] == p.Succs[1] {
			continue
		}
		if reads(iff.Cond) {
			return true
		}
	}
	return false
}

// otherCounter reports whether test reads a φ-node of h other than phi
// that steps by a constant on every back edge: another counter of the loop.
func otherCounter(h *ssa.BasicBlock, phi *ssa.Phi, test ssa.Value, body map[*ssa.BasicBlock]bool) bool {
	for _, in := range h.Instrs {
		other, ok := in.(*ssa.Phi)
		if !ok {
			break
		}
		if other == phi || !Uses(test, other, make(map[ssa.Value]bool)) {
			continue
		}
		steps := true
		for j, e := range other.Edges {
			if j < len(h.Preds) && body[h.Preds[j]] {
				if l := linear(e); l.base != other || l.off == 0 {
					steps = false
				}
			}
		}
		if steps {
			return true
		}
	}
	return false
}

// logsAt reports whether the log block b may run on the last iteration
// of the loop headed by h, whose counter is phi: each branch inside the loop
// that decides b and reads the counter, other than the loop's own tests, leads
// to b at the counter's last value. A branch the rule cannot read, such as
// i%2 == 0, is taken to lead away, which leans toward silence.
func logsAt(h, b *ssa.BasicBlock, phi *ssa.Phi, lc counted, body map[*ssa.BasicBlock]bool) bool {
	for d := b; d != nil && d != h; d = d.Idom() {
		if len(d.Preds) != 1 {
			continue
		}
		p := d.Preds[0]
		iff, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
		if !ok || lc.isTest[p] || !h.Dominates(p) || p.Succs[0] == p.Succs[1] {
			continue
		}
		// A guard on another counter of the loop, as j > 1 is when j
		// counts down beside i, cannot be read at i's last value.
		if otherCounter(h, phi, iff.Cond, body) {
			return false
		}
		if !Uses(iff.Cond, phi, make(map[ssa.Value]bool)) {
			continue
		}
		v, ok := at(iff.Cond, phi, lc.last, lc.step)
		if !ok || v != (d == p.Succs[0]) {
			return false
		}
	}
	return true
}

// Uses reports whether v is computed from phi, through arithmetic,
// comparisons and conversions.
func Uses(v ssa.Value, phi *ssa.Phi, seen map[ssa.Value]bool) bool {
	return reaches(v, func(x ssa.Value) bool { return x == ssa.Value(phi) }, seen)
}

// reaches reports whether v is computed from a value hit holds for,
// through arithmetic, comparisons and conversions. It stops at a load or a
// receive, which reads what memory or a channel holds at that point.
func reaches(v ssa.Value, hit func(ssa.Value) bool, seen map[ssa.Value]bool) bool {
	if hit(v) {
		return true
	}
	if seen[v] || len(seen) > 64 {
		return false
	}
	seen[v] = true
	switch x := v.(type) {
	case *ssa.BinOp:
		return reaches(x.X, hit, seen) || reaches(x.Y, hit, seen)
	case *ssa.UnOp:
		return x.Op != token.MUL && x.Op != token.ARROW && reaches(x.X, hit, seen)
	case *ssa.Convert:
		return reaches(x.X, hit, seen)
	case *ssa.ChangeType:
		return reaches(x.X, hit, seen)
	case *ssa.Phi:
		// A counter changed in the body is a φ-node made from it.
		return slices.ContainsFunc(x.Edges, func(e ssa.Value) bool { return reaches(e, hit, seen) })
	}
	return false
}

// Lin is a value in linear form: base plus off, or off alone when base
// is nil.
type Lin struct {
	base ssa.Value
	off  int64
}

// linear reads v as a base plus a constant.
func linear(v ssa.Value) Lin {
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value != nil && x.Value.Kind() == constant.Int {
			if n, exact := constant.Int64Val(x.Value); exact {
				return Lin{off: n}
			}
		}
	case *ssa.Convert:
		return linear(x.X)
	case *ssa.BinOp:
		l, r := linear(x.X), linear(x.Y)
		switch {
		case x.Op == token.ADD && r.base == nil:
			return Lin{base: l.base, off: l.off + r.off}
		case x.Op == token.ADD && l.base == nil:
			return Lin{base: r.base, off: l.off + r.off}
		case x.Op == token.SUB && r.base == nil:
			return Lin{base: l.base, off: l.off - r.off}
		}
	}
	return Lin{base: v}
}

// counted is what a loop's tests of its counter say: each test, and the
// last value of the counter on which the log can run, when every test can be
// read.
type counted struct {
	tests  []exitTest
	isTest map[*ssa.BasicBlock]bool
	last   Lin
	step   int64
	known  bool
}

// exitTest is a branch that ends a loop by its counter: the exit edge, and
// the counter's value in the iteration whose log the exit follows.
type exitTest struct {
	exit [2]*ssa.BasicBlock
	at   Lin
}

// counterOf finds the tests of phi, a number defined at the head h of a
// loop holding b, by which the loop ends: branches inside the loop with one
// edge out of it, whose condition reads phi. The head's condition, a test at
// the bottom of the body and a break in the middle all count. A φ-node no
// such test reads, such as a count of failures, is not a counter.
//
// Each test is read when phi steps by 1 or -1 and the test compares it with
// one bound. A test before the log in the iteration ends the loop on the next
// iteration, so the log it follows ran on the last value that passes it. A
// test after the log ends the loop in the iteration that logged, on the first
// value that fails. The log runs on no value past the least of these.
func counterOf(h, b *ssa.BasicBlock, phi *ssa.Phi, body map[*ssa.BasicBlock]bool) (counted, bool) {
	if bt, ok := phi.Type().Underlying().(*types.Basic); !ok || bt.Info()&types.IsNumeric == 0 {
		return counted{}, false
	}
	// Every back edge must step the counter by the same 1 or -1. A body
	// that adds 2 on one path and 1 on another has no last value to read.
	var step int64
	for j, e := range phi.Edges {
		if j >= len(h.Preds) || !body[h.Preds[j]] {
			continue
		}
		l := linear(e)
		if l.base != phi || (l.off != 1 && l.off != -1) || (step != 0 && l.off != step) {
			step = 0
			break
		}
		step = l.off
	}
	lc := counted{isTest: make(map[*ssa.BasicBlock]bool), step: step, known: step != 0}
	for _, p := range h.Parent().Blocks {
		cmp, exit, in0, ok := exitOf(p, body)
		if !ok || (!Uses(cmp.X, phi, map[ssa.Value]bool{}) && !Uses(cmp.Y, phi, map[ssa.Value]bool{})) {
			continue
		}
		t := exitTest{exit: exit}
		if lc.known {
			// A test in the log's own block comes after the log.
			at, ok := LastOf(cmp, in0, phi, step, p == b || !p.Dominates(b))
			if ok && (len(lc.tests) == 0 || at.base == lc.last.base) {
				t.at = at
				if len(lc.tests) == 0 || (step > 0 && at.off < lc.last.off) || (step < 0 && at.off > lc.last.off) {
					lc.last = at
				}
			} else {
				lc.known = false
			}
		}
		lc.isTest[p] = true
		lc.tests = append(lc.tests, t)
	}
	if len(lc.tests) == 0 {
		return counted{}, false
	}
	return lc, true
}

// LastOf is the counter's value on the last iteration a test cmp lets
// run: stay says whether the loop goes on when cmp holds, after whether the
// test comes after the log in the iteration.
func LastOf(cmp *ssa.BinOp, stay bool, phi *ssa.Phi, step int64, after bool) (Lin, bool) {
	op, lhs, rhs := cmp.Op, linear(cmp.X), linear(cmp.Y)
	if lhs.base != ssa.Value(phi) {
		lhs, rhs = rhs, lhs
		op = cond.Flip(op)
	}
	if lhs.base != ssa.Value(phi) || rhs.base == ssa.Value(phi) {
		return Lin{}, false
	}
	if !stay {
		op = cond.Negate(op)
	}
	// Counting toward a bound, going on while it is not reached is going on
	// while it is below it, or above it when counting down.
	if op == token.NEQ {
		op = token.LSS
		if step < 0 {
			op = token.GTR
		}
	}
	// The loop goes on while phi + lhs.off op rhs.
	k := lhs.off
	var last int64
	switch {
	case step > 0 && op == token.LSS:
		last = rhs.off - k - 1
	case step > 0 && op == token.LEQ:
		last = rhs.off - k
	case step < 0 && op == token.GTR:
		last = rhs.off - k + 1
	case step < 0 && op == token.GEQ:
		last = rhs.off - k
	default:
		return Lin{}, false
	}
	if after {
		last += step
	}
	return Lin{base: rhs.base, off: last}, true
}

// at evaluates the comparison test with phi at the value last, when both
// sides are linear over one base. Against a last value over a bound, as n-1
// is, a guard that compares the counter with a constant is read for a bound
// far from where the counter starts. The counter moves by step, so its last
// value grows without limit when step is 1 and falls when it is -1. i > 0
// then holds and i < 2 fails, as each does for all but a few bounds. Against
// another bound, as i < *last is, or a bound in the guard against a constant
// last value, as i < m is against 2, nothing is known.
func at(test ssa.Value, phi *ssa.Phi, last Lin, step int64) (v, ok bool) {
	cmp, isCmp := test.(*ssa.BinOp)
	if !isCmp {
		return false, false
	}
	op, lhs, rhs := cmp.Op, linear(cmp.X), linear(cmp.Y)
	if lhs.base != ssa.Value(phi) {
		lhs, rhs = rhs, lhs
		op = cond.Flip(op)
	}
	if lhs.base != ssa.Value(phi) {
		return false, false
	}
	lhs = Lin{base: last.base, off: last.off + lhs.off}
	if rhs.base == ssa.Value(phi) {
		rhs = Lin{base: last.base, off: last.off + rhs.off}
	}
	if lhs.base != rhs.base && !cond.Same(lhs.base, rhs.base, 0) {
		if lhs.base == nil || rhs.base != nil || Uses(lhs.base, phi, map[ssa.Value]bool{}) {
			return false, false
		}
		return farHolds(op, step)
	}
	d := lhs.off - rhs.off
	switch op {
	case token.EQL:
		return d == 0, true
	case token.NEQ:
		return d != 0, true
	case token.LSS:
		return d < 0, true
	case token.LEQ:
		return d <= 0, true
	case token.GTR:
		return d > 0, true
	case token.GEQ:
		return d >= 0, true
	}
	return false, false
}

// farHolds is the value of counter op c, for a constant c, once the counter
// is far past c in the direction it steps.
func farHolds(op token.Token, step int64) (v, ok bool) {
	switch op {
	case token.EQL:
		return false, true
	case token.NEQ:
		return true, true
	case token.LSS, token.LEQ:
		return step < 0, step != 0
	case token.GTR, token.GEQ:
		return step > 0, step != 0
	}
	return false, false
}
