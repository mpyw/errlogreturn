package internal

import (
	"go/token"
	"go/types"
	"math"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/store"
	"github.com/mpyw/errlogreturn/internal/typeutil"
)

// summary is what a caller needs to know about a function. Inputs are
// numbered as the function's parameters, receiver first, followed by its free
// variables.
//
//declscope:shared
type summary struct {
	// flows[i] is a bit set of the results input i may carry into.
	flows []uint64
	// logs[i] reports that input i is logged on every path that returns.
	logs []bool
	// must[i] reports that the function assigns the whole of what input i
	// points to on every path that returns, as a closure that sets a
	// captured err does.
	must []bool
	// fields lists the results made from memory below an input, where the
	// input itself does not flow: a getter's result is one field of its
	// receiver.
	fields []FactFieldFlow
	// writes[i] lists the paths below input i that the function may write,
	// itself or through a call it hands the pointer to. An empty path is
	// everything input i points to.
	writes [][][]int
	// begun reports that logs, must and writes are being found or found.
	//
	//declscope:private
	begun bool
	// flowed reports that flows and fields are final.
	//
	//declscope:private
	flowed bool
}

// summaryBook holds every summary computed in the pass.
//
//declscope:shared
type summaryBook struct {
	//declscope:private
	summaries map[*ssa.Function]*summary
	// flowsOpen maps each function whose flows may still change to the place
	// in flowsStack of the oldest function its flows read before that one was
	// done.
	//
	//declscope:private
	flowsOpen map[*ssa.Function]int
	// flowsStack holds the functions whose flows are being computed, the
	// outermost first.
	//
	//declscope:private
	flowsStack []*summaryFrame
}

// summaryFrame is a function whose flows are being computed.
type summaryFrame struct {
	// low is the place in flowsStack of the oldest function whose open flows
	// this one read, or the most an int holds when it read none.
	low int
	// members are the functions done after this one began that read the
	// open flows of this one or of a function before it.
	members []*ssa.Function
}

// summaryEntry is fn's summary, made empty on first use. A call that comes
// back to a function whose writes are not yet found reads it as writing every
// pointer it is handed, which leans toward silence: a variable a call may
// write matches nothing afterwards.
func (c *checker) summaryEntry(fn *ssa.Function) *summary {
	if s, ok := c.summaries[fn]; ok {
		return s
	}
	if c.summaries == nil {
		c.summaries = make(map[*ssa.Function]*summary)
	}
	ins := summaryInputs(fn)
	s := &summary{flows: make([]uint64, len(ins)), logs: make([]bool, len(ins)), writes: make([][][]int, len(ins))}
	for i, in := range ins {
		if _, iface := in.Type().Underlying().(*types.Interface); summaryPointer(in) && !iface {
			s.writes[i] = [][]int{{}}
		}
	}
	c.summaries[fn] = s
	return s
}

// summary reduces fn to what a caller needs, computing it on first use.
//
// The entry is stored before its logs and writes are filled, so a recursive
// call reads them as saying nothing yet. That leans toward silence: a
// recursion can only make a function log less than it does. Its flows are
// found first, in full (summaryFlows).
//
//declscope:shared
func (c *checker) summary(fn *ssa.Function) *summary {
	s := c.summaryEntry(fn)
	if s.begun {
		return s
	}
	s.begun = true
	c.summaryFlows(fn)
	ins := summaryInputs(fn)
	copy(s.logs, c.summaryLogs(fn, ins))
	copy(s.writes, c.summaryWrites(fn, ins))
	s.must = summaryMust(fn, ins)
	return s
}

// summaryFlows fills the flows and fields of fn and returns its summary.
//
// flows is a may field, so the table to store is the least one that every
// return keeps: a return that calls back into a function whose flows are
// still being found reads a table that may grow. The functions that read one
// another's open flows are a cluster, which the oldest of them, its root,
// computes again until no table of it changes, as Tarjan's algorithm finds a
// strongly connected component. Each pass only adds to flows and to fields,
// whose paths walkerMaxPath bounds, so the repetition ends. A function read
// before its cluster is done reads the table as it stands, which leans
// toward silence; only a summary asked for from inside a flows walk, by a
// read of memory, can do that.
//
//declscope:shared
func (c *checker) summaryFlows(fn *ssa.Function) *summary {
	s := c.summaryEntry(fn)
	if d, open := c.flowsOpen[fn]; open {
		if n := len(c.flowsStack); n > 0 {
			c.flowsStack[n-1].low = min(c.flowsStack[n-1].low, d)
		}
		return s
	}
	if s.flowed {
		return s
	}
	if c.flowsOpen == nil {
		c.flowsOpen = make(map[*ssa.Function]int)
	}
	d := len(c.flowsStack)
	c.flowsOpen[fn] = d
	fr := &summaryFrame{low: math.MaxInt}
	c.flowsStack = append(c.flowsStack, fr)
	c.summaryReturns(fn)
	// A root passes over its whole cluster until a pass changes nothing.
	for changed := true; fr.low == d && changed; {
		changed = c.summaryReturns(fn)
		for _, m := range fr.members {
			changed = c.summaryReturns(m) || changed
		}
	}
	c.flowsStack = c.flowsStack[:d]
	if fr.low < d {
		parent := c.flowsStack[d-1]
		parent.low = min(parent.low, fr.low)
		parent.members = append(append(parent.members, fn), fr.members...)
		c.flowsOpen[fn] = fr.low
		for _, m := range fr.members {
			c.flowsOpen[m] = fr.low
		}
		return s
	}
	for _, m := range append(fr.members, fn) {
		delete(c.flowsOpen, m)
		c.summaries[m].flowed = true
	}
	return s
}

// summaryReturns adds to the flows and fields of fn what each of its returns
// may hand back, reading the flows of its callees as they stand, and reports
// whether it added anything.
func (c *checker) summaryReturns(fn *ssa.Function) bool {
	s := c.summaries[fn]
	ins := summaryInputs(fn)
	changed := false
	for _, b := range fn.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		for j, r := range ret.Results {
			if j >= 64 {
				break
			}
			got, fields := c.walkerInputs(fn, []ssa.Value{r}, ret)
			for i, in := range ins {
				was := s.flows[i]
				switch {
				case got[in]:
					s.flows[i] |= 1 << j
				case len(fields[in]) > summaryMaxPaths:
					s.flows[i] |= 1 << j
				default:
					for _, p := range fields[in] {
						var added bool
						s.fields, added = summaryAddField(s.fields, FactFieldFlow{In: i, Out: j, Path: p})
						changed = changed || added
					}
				}
				changed = changed || s.flows[i] != was
			}
		}
	}
	return changed
}

// summaryMust finds the inputs fn stores to as a whole on every path that
// returns: a store to *p in a block that dominates every return, before the
// return when it is the same block.
func summaryMust(fn *ssa.Function, ins []ssa.Value) []bool {
	out := make([]bool, len(ins))
	var rets []*ssa.BasicBlock
	for _, b := range fn.Blocks {
		if _, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			rets = append(rets, b)
		}
	}
	if len(rets) == 0 {
		return out
	}
	for i, in := range ins {
		for _, r := range *in.Referrers() {
			st, ok := r.(*ssa.Store)
			if !ok || st.Addr != in {
				continue
			}
			all := true
			for _, rb := range rets {
				if !st.Block().Dominates(rb) {
					all = false
					break
				}
			}
			if all {
				out[i] = true
			}
		}
	}
	return out
}

// summaryWrites finds what fn may write below each input: the paths it stores
// into, the paths a call it hands the input to writes, and everything below
// an input passed where the analysis loses it, such as stored in memory.
func (c *checker) summaryWrites(fn *ssa.Function, ins []ssa.Value) [][][]int {
	out := make([][][]int, len(ins))
	pos := make(map[ssa.Value]int, len(ins))
	for i, in := range ins {
		if summaryPointer(in) {
			pos[in] = i
		}
	}
	if len(pos) == 0 {
		return out
	}
	// A local variable an input is copied into, as a closure's capture is,
	// is the input under another name: the last input stored to it, in
	// block order. A write through it writes the input, and a store to the
	// whole variable only replaces the copy. A variable stored one input and
	// then another is the last alone, which misses a write through the first
	// (alias_miss). An interface stored in a local struct is no copy, and a
	// write through it after a load is missed (ifaceStore_miss).
	alias := make(map[ssa.Value]int)
	var locals []ssa.Value
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Store:
				a, ok := in.Addr.(*ssa.Alloc)
				if !ok {
					continue
				}
				if i, ok := pos[in.Val]; ok {
					if _, seen := alias[a]; !seen {
						locals = append(locals, a)
					}
					alias[a] = i
				}
			case *ssa.Phi:
				locals = append(locals, in)
			case *ssa.Call:
				locals = append(locals, in)
			case *ssa.Extract:
				locals = append(locals, in)
			}
		}
	}
	// add adds the path below root to the input root names: the input
	// itself, each input a φ-node's edges reach or a call returns, or the
	// input a variable is a copy of, where the path loads it. seen holds the
	// φ-nodes being followed, so a cycle of them ends. steps counts the calls,
	// which end past summaryMaxSteps.
	steps := 0
	var add func(root ssa.Value, path []int, seen []ssa.Value)
	add = func(root ssa.Value, path []int, seen []ssa.Value) {
		if steps++; steps > summaryMaxSteps {
			return
		}
		if i, ok := pos[root]; ok {
			out[i] = summaryAddPath(out[i], path)
			return
		}
		if phi, ok := root.(*ssa.Phi); ok {
			if slices.Contains(seen, root) {
				return
			}
			seen = append(seen[:len(seen):len(seen)], root)
			for _, e := range phi.Edges {
				r, base := store.Locate(typeutil.Unbox(e))
				add(r, store.Join(base, path), seen)
			}
			return
		}
		if call, idx, ok := summaryCallResult(root); ok {
			for _, w := range summaryPointsTo(call, idx) {
				if r, base := store.LocateArg(w.Val); r != nil {
					add(r, slices.Concat(base, w.Path, path), seen)
				}
			}
			return
		}
		if x, ok := summaryAsserted(root); ok {
			// Everything below a slice, a map or a channel is its
			// elements. A caller may hand over a pointer to a struct,
			// which another case asserts, and none of its fields is
			// written.
			if len(path) == 0 {
				switch root.Type().Underlying().(type) {
				case *types.Slice, *types.Map, *types.Chan:
					path = []int{store.Elem}
				}
			}
			r, base := store.Locate(x)
			add(r, store.Join(base, path), seen)
			return
		}
		if i, ok := alias[root]; ok && len(path) > 0 && path[0] == store.Deref {
			out[i] = summaryAddPath(out[i], path[1:])
		}
	}
	// addAll takes each input that add could reach from root to be written
	// everywhere. It enters each value once, as it reads no path. cell tells
	// that the write may be to the memory root points to itself.
	var addAll func(root ssa.Value, cell bool, seen map[ssa.Value]bool)
	addAll = func(root ssa.Value, cell bool, seen map[ssa.Value]bool) {
		if seen[root] {
			return
		}
		seen[root] = true
		i, ok := pos[root]
		if !ok {
			i, ok = alias[root]
		}
		if ok {
			out[i] = summaryEverywhere(ins[i], cell || slices.ContainsFunc(out[i], func(p []int) bool { return len(p) == 0 }))
			return
		}
		if phi, ok := root.(*ssa.Phi); ok {
			for _, e := range phi.Edges {
				r, _ := store.Locate(typeutil.Unbox(e))
				addAll(r, cell, seen)
			}
			return
		}
		if call, idx, ok := summaryCallResult(root); ok {
			for _, w := range summaryPointsTo(call, idx) {
				if r, _ := store.LocateArg(w.Val); r != nil {
					addAll(r, cell, seen)
				}
			}
			return
		}
		if x, ok := summaryAsserted(root); ok {
			r, _ := store.Locate(x)
			addAll(r, cell, seen)
		}
	}
	write := func(root ssa.Value, path []int) {
		steps = 0
		add(root, path, nil)
		if steps > summaryMaxSteps {
			addAll(root, len(path) == 0, map[ssa.Value]bool{})
		}
	}
	idx := c.walkerIndex(fn)
	for _, root := range slices.Concat(ins, locals) {
		for _, w := range idx.Rooted(root) {
			write(root, w.Path)
		}
	}
	hit := func(v ssa.Value, rel []int) {
		if r, base := store.LocateArg(v); r != nil {
			write(r, store.Join(base, rel))
		}
	}
	// An interface is not a pointer the function can lose by storing it:
	// only a callee that asserts it can write through it. Storing an error
	// in a struct writes nothing.
	lose := func(v ssa.Value) {
		if _, iface := typeutil.Unbox(v).Type().Underlying().(*types.Interface); !iface {
			hit(v, nil)
		}
	}
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case ssa.CallInstruction:
				for _, w := range c.calleeWrites(in.Common()) {
					hit(w.Val, w.Path)
				}
			case *ssa.Store:
				// A store to a local variable that holds an input, as a
				// cursor that steps from it does, is read through alias,
				// and loses nothing.
				if _, a := alias[in.Addr]; !a {
					lose(in.Val)
				}
			case *ssa.MakeClosure:
				// A closure writes what its own summary says it does.
				for _, w := range c.calleeClosureWrites(in) {
					hit(w.Val, w.Path)
				}
			case *ssa.Send:
				lose(in.X)
			case *ssa.MapUpdate:
				lose(in.Value)
			case *ssa.MakeInterface:
				// A pointer converted to an interface may be written by
				// whoever receives it. Unboxed arguments are judged by
				// the call above; any other use is lost.
				if !summaryOnlyArgument(in) {
					lose(in.X)
				}
			}
		}
	}
	return out
}

// summaryAsserted is the interface that v is asserted out of, when v is the
// value of an assertion with ok, as in a case of a type switch. An assertion
// without ok needs no rule here: store.Locate goes through it.
func summaryAsserted(v ssa.Value) (ssa.Value, bool) {
	if ex, ok := v.(*ssa.Extract); ok {
		if ta, ok := ex.Tuple.(*ssa.TypeAssert); ok {
			return ta.X, true
		}
	}
	return nil, false
}

// summaryCallResult reports the call that v is a result of, and which result.
func summaryCallResult(v ssa.Value) (*ssa.Call, int, bool) {
	switch v := v.(type) {
	case *ssa.Call:
		return v, 0, true
	case *ssa.Extract:
		call, ok := v.Tuple.(*ssa.Call)
		return call, v.Index, ok
	}
	return nil, 0, false
}

// summaryPointsTo lists where result idx of a call may point: the inputs that
// the callee returns itself, or a pointer it loads below one, by path. It is
// narrower than calleeFlows, which also names an input that a new value is
// made from: a write through a clone of *p does not write p (#68).
//
// It reads the body, so it lists nothing for a function of another package.
func summaryPointsTo(call *ssa.Call, idx int) []store.Written {
	fn := call.Call.StaticCallee()
	if fn == nil {
		return nil
	}
	ins, args := summaryInputs(fn), resolveCallee(call.Common()).inputs
	var out []store.Written
	for _, b := range fn.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		root, path := store.LocateArg(ret.Results[idx])
		if i := slices.Index(ins, root); root != nil && i >= 0 && i < len(args) {
			// One entry for an input that several returns name: a walk
			// through a chain of such calls would double at each.
			if !slices.ContainsFunc(out, func(w store.Written) bool { return w.Val == args[i] && slices.Equal(w.Path, path) }) {
				out = append(out, store.Written{Val: args[i], Path: path})
			}
		}
	}
	return out
}

// summaryAddField adds ff to fields, unless a flow from the same input to the
// same result already holds its path. The function's returns each add their
// own, and a getter with four returns would otherwise list one flow four
// times.
func summaryAddField(fields []FactFieldFlow, ff FactFieldFlow) ([]FactFieldFlow, bool) {
	if slices.ContainsFunc(fields, func(f FactFieldFlow) bool {
		return f.In == ff.In && f.Out == ff.Out && summaryPrefix(f.Path, ff.Path)
	}) {
		return fields, false
	}
	kept := fields[:0:0]
	for _, f := range fields {
		if f.In != ff.In || f.Out != ff.Out || !summaryPrefix(ff.Path, f.Path) {
			kept = append(kept, f)
		}
	}
	return append(kept, FactFieldFlow{In: ff.In, Out: ff.Out, Path: append([]int{}, ff.Path...)}), true
}

// summaryMaxPaths bounds the paths kept for one input. Past it, the input is
// taken to be written everywhere.
const summaryMaxPaths = 8

// summaryMaxSteps bounds the values followed for one write. The ways back to
// the inputs double with each if c { p = p.next } or if c { p, q = q, p } in a row.
// Past it, each input that the write may reach is taken to be written
// everywhere.
const summaryMaxSteps = 1000

// summaryEverywhere is the paths of a write anywhere below in. For a pointer to
// a variable that holds a pointer, such as a closure's capture, the empty path
// is a store to the variable alone. What the variable points to is then a path
// of its own, and cell tells whether the variable may be stored to as well.
func summaryEverywhere(in ssa.Value, cell bool) [][]int {
	if p, ok := in.Type().Underlying().(*types.Pointer); ok {
		switch p.Elem().Underlying().(type) {
		case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Interface:
			if cell {
				return [][]int{{}, {store.Deref}}
			}
			return [][]int{{store.Deref}}
		}
	}
	return [][]int{{}}
}

// summaryAddPath adds path to paths, unless a path already there holds it. The
// empty path holds every other one.
func summaryAddPath(paths [][]int, path []int) [][]int {
	if slices.ContainsFunc(paths, func(p []int) bool { return summaryPrefix(p, path) }) {
		return paths
	}
	kept := paths[:0:0]
	for _, p := range paths {
		if !summaryPrefix(path, p) {
			kept = append(kept, p)
		}
	}
	if len(kept) >= summaryMaxPaths {
		return [][]int{{}}
	}
	return append(kept, append([]int{}, path...))
}

// summaryPrefix reports whether p is a prefix of q.
func summaryPrefix(p, q []int) bool {
	return len(p) <= len(q) && slices.Equal(p, q[:len(p)])
}

// summaryOnlyArgument reports whether every use of mi is as an argument of a
// call, where calleeWrites judges it, or as a result, which hands it to the
// caller.
func summaryOnlyArgument(mi *ssa.MakeInterface) bool {
	for _, r := range *mi.Referrers() {
		switch r.(type) {
		case ssa.CallInstruction, *ssa.Return:
		default:
			return false
		}
	}
	return true
}

// summaryPointer reports whether a value of in's type refers to memory a
// callee could write: a pointer, a map, a slice, a channel, or an interface,
// which may hold a pointer.
func summaryPointer(in ssa.Value) bool {
	switch in.Type().Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Interface:
		return true
	}
	return false
}

// summaryInputs numbers a function's inputs: parameters, receiver first, then
// free variables.
func summaryInputs(fn *ssa.Function) []ssa.Value {
	ins := make([]ssa.Value, 0, len(fn.Params)+len(fn.FreeVars))
	for _, p := range fn.Params {
		ins = append(ins, p)
	}
	for _, fv := range fn.FreeVars {
		ins = append(ins, fv)
	}
	return ins
}

// summaryLogs finds the inputs that fn logs on every path that returns.
//
// It is a forward must-analysis: a block's set is the intersection over its
// predecessors, joined with what the block itself logs. An edge on which an
// input is known to be nil satisfies that input, since a nil error is not a
// failure to log. A function with no return logs nothing.
func (c *checker) summaryLogs(fn *ssa.Function, ins []ssa.Value) []bool {
	n := len(ins)
	if n == 0 || len(fn.Blocks) == 0 {
		return nil
	}
	// Only an input that can carry an error is said to be logged. A log
	// call logs its receiver too, and a helper handed a logger would
	// otherwise be said to log the logger.
	pos := make(map[ssa.Value]int, n)
	for i, in := range ins {
		if typeutil.MayCarry(in.Type()) || summaryCapturesCarrier(in) {
			pos[in] = i
		}
	}

	gen := make([][]bool, len(fn.Blocks))
	for _, b := range fn.Blocks {
		gen[b.Index] = make([]bool, n)
		for _, instr := range b.Instrs {
			u, ok := c.sinkAt(instr)
			if !ok {
				continue
			}
			// The logged value must carry the input. A merge of err
			// and another error logs err only on some paths.
			for in := range c.walkerMustInputs(fn, u.values, instr) {
				if i, ok := pos[in]; ok {
					gen[b.Index][i] = true
				}
			}
		}
	}

	out := make([][]bool, len(fn.Blocks))
	for i := range out {
		out[i] = summaryFull(n)
	}
	for changed := true; changed; {
		changed = false
		for _, b := range fn.Blocks {
			in := make([]bool, n)
			if len(b.Preds) > 0 {
				in = summaryFull(n)
				for _, p := range b.Preds {
					edge := slices.Clone(out[p.Index])
					if i, ok := summaryNilEdge(p, b, pos); ok {
						edge[i] = true
					}
					for k := range in {
						in[k] = in[k] && edge[k]
					}
				}
			}
			for k := range in {
				in[k] = in[k] || gen[b.Index][k]
			}
			if !slices.Equal(in, out[b.Index]) {
				out[b.Index] = in
				changed = true
			}
		}
	}

	logs := summaryFull(n)
	returns := false
	for _, b := range fn.Blocks {
		if _, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); !ok {
			continue
		}
		returns = true
		for k := range logs {
			logs[k] = logs[k] && out[b.Index][k]
		}
	}
	if !returns {
		return nil
	}
	return logs
}

// summaryNilEdge reports the input that is known to be nil on the edge from p to
// b, when p branches on comparing it with nil.
func summaryNilEdge(p, b *ssa.BasicBlock, pos map[ssa.Value]int) (int, bool) {
	iff, ok := p.Instrs[len(p.Instrs)-1].(*ssa.If)
	if !ok {
		return 0, false
	}
	cmp, ok := iff.Cond.(*ssa.BinOp)
	if !ok || (cmp.Op != token.EQL && cmp.Op != token.NEQ) {
		return 0, false
	}
	x := cmp.X
	if summaryIsNil(x) {
		x = cmp.Y
	} else if !summaryIsNil(cmp.Y) {
		return 0, false
	}
	nilSide := p.Succs[0]
	if cmp.Op == token.NEQ {
		nilSide = p.Succs[1]
	}
	if nilSide != b {
		return 0, false
	}
	i, ok := pos[summaryInputBehind(x)]
	return i, ok
}

// summaryInputBehind strips conversions and a load through a free variable, to find
// the input a compared value is.
func summaryInputBehind(v ssa.Value) ssa.Value {
	for {
		switch x := v.(type) {
		case *ssa.MakeInterface:
			v = x.X
		case *ssa.ChangeInterface:
			v = x.X
		case *ssa.ChangeType:
			v = x.X
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return v
			}
			if _, ok := x.X.(*ssa.FreeVar); !ok {
				return v
			}
			v = x.X
		default:
			return v
		}
	}
}

// summaryCapturesCarrier reports whether in is a free variable capturing a
// variable that can carry an error. A captured variable is passed by address.
func summaryCapturesCarrier(in ssa.Value) bool {
	fv, ok := in.(*ssa.FreeVar)
	if !ok {
		return false
	}
	ptr, ok := fv.Type().Underlying().(*types.Pointer)
	return ok && typeutil.MayCarry(ptr.Elem())
}

func summaryIsNil(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil()
}

func summaryFull(n int) []bool {
	return slices.Repeat([]bool{true}, n)
}
