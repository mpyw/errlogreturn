package internal

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/errlogreturn/internal/known"
	"github.com/mpyw/errlogreturn/internal/store"
	"github.com/mpyw/errlogreturn/internal/typeutil"
)

// callee is a resolved call target.
//
//declscope:shared
type callee struct {
	// obj is the declared function or method, when there is one. It is nil
	// for a function literal and for a synthetic wrapper, which are read
	// from their bodies instead.
	obj *types.Func
	// inputs are the values passed, numbered the way a summary numbers
	// them: receiver and arguments, then closure bindings.
	inputs []ssa.Value
	// builtin is set for a call to a builtin function.
	builtin *ssa.Builtin
	// fn is the function called, when it is known statically.
	//
	//declscope:private
	fn *ssa.Function
}

// resolveCallee finds what a call calls, and numbers its inputs the way the
// callee's summary does.
//
//declscope:shared
func resolveCallee(cc *ssa.CallCommon) callee {
	if cc.IsInvoke() {
		inputs := append([]ssa.Value{cc.Value}, cc.Args...)
		return callee{obj: cc.Method, inputs: inputs}
	}
	switch f := cc.Value.(type) {
	case *ssa.Function:
		return callee{fn: f, obj: typeutil.Func(f), inputs: cc.Args}
	case *ssa.MakeClosure:
		fn, _ := f.Fn.(*ssa.Function)
		cl := callee{fn: fn, inputs: slices.Concat(cc.Args, f.Bindings)}
		if fn != nil {
			cl.obj = typeutil.Func(fn)
		}
		return cl
	case *ssa.Builtin:
		return callee{builtin: f, inputs: cc.Args}
	}
	return callee{inputs: cc.Args}
}

// calleeDeclared is the declared method a call reaches, for naming it. It is
// obj, or for a method value or a method expression, the method that the
// synthetic wrapper calls. It is nil for a function literal.
//
//declscope:shared
func (cl callee) calleeDeclared() *types.Func {
	if cl.obj != nil {
		return cl.obj
	}
	if cl.fn != nil && cl.fn.Synthetic != "" {
		if obj, ok := cl.fn.Object().(*types.Func); ok {
			return obj.Origin()
		}
	}
	return nil
}

// calleeWrites lists what a call may write, for the write index. A callee
// with a summary writes what the summary says. A declared function with
// neither a body nor a fact writes nothing: a fact is exported whenever a
// function writes, so no fact means none. An interface method and a function
// value are unknown, and write everything below every pointer they are
// handed. A closure handed to any call writes what its summary says, since
// the call may run it.
//
//declscope:shared
func (c *checker) calleeWrites(cc *ssa.CallCommon) []store.Written {
	cl := resolveCallee(cc)
	if cl.builtin != nil {
		switch cl.builtin.Name() {
		case "copy", "clear", "delete":
			if len(cl.inputs) > 0 {
				return []store.Written{{Val: cl.inputs[0]}}
			}
		case "append":
			var out []store.Written
			for _, s := range calleeResliced(cl.inputs[0], map[ssa.Value]bool{}) {
				out = append(out, store.Written{Val: s, Path: []int{store.Elem}})
			}
			return out
		}
		return nil
	}
	if cl.obj != nil && known.Package(cl.obj) {
		return nil
	}
	var out []store.Written
	for _, v := range cl.inputs {
		if mc, ok := v.(*ssa.MakeClosure); ok {
			out = append(out, c.calleeClosureWrites(mc)...)
		}
	}
	if !cc.IsInvoke() {
		if s := c.calleeSummary(cl); s != nil {
			for i, in := range cl.inputs {
				if i < len(s.writes) {
					for _, p := range s.writes[i] {
						must := calleeWhole(p) && i < len(s.must) && s.must[i]
						out = append(out, store.Written{Val: in, Path: p, Must: must})
					}
				}
			}
			return out
		}
		if cl.obj != nil {
			return out
		}
	}
	for i, in := range cl.inputs {
		// The receiver of an interface method is the interface value
		// itself, not a pointer the caller handed over.
		if i == 0 && cc.IsInvoke() {
			continue
		}
		out = append(out, store.Written{Val: in})
	}
	return out
}

// calleeResliced lists the slice expressions with an upper bound that v, the
// slice an append grows, comes from: s[:0] in append(s[:0], x), and in a loop
// that appends to out := s[:0]. Elements of s past the bound are overwritten.
// An append to a slice that was not cut writes past its length, which nothing
// that holds the slice reads.
//
// Each φ-node is entered once for the whole walk, not once for each path to it.
// The paths double with each if c { b = append(b, x) } in a row, and what a
// φ-node adds to the list is the same on all of them.
func calleeResliced(v ssa.Value, seen map[ssa.Value]bool) []ssa.Value {
	switch x := v.(type) {
	case *ssa.Slice:
		// make with a constant capacity is a slice of a new array.
		if a, ok := x.X.(*ssa.Alloc); ok && a.Comment == "makeslice" {
			return nil
		}
		// s[:n:n] has no room, so the append copies.
		if x.High != nil && x.Max != x.High {
			return []ssa.Value{x}
		}
		return calleeResliced(x.X, seen)
	case *ssa.ChangeType:
		return calleeResliced(x.X, seen)
	case *ssa.Call:
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
			return calleeResliced(x.Call.Args[0], seen)
		}
	case *ssa.Phi:
		if seen[v] {
			return nil
		}
		seen[v] = true
		var out []ssa.Value
		for _, e := range x.Edges {
			out = append(out, calleeResliced(e, seen)...)
		}
		return out
	}
	return nil
}

// calleeWhole reports whether path p of a summary's writes stands for the whole
// of the input. A write past the limit of the walk has the step store.Any, and
// the list then drops the empty path, which that step holds.
func calleeWhole(p []int) bool {
	return len(p) == 0 || p[0] == store.Any
}

// calleeClosureWrites lists what a closure may write through the variables it
// captured, for a closure handed to a call that may run it.
//
//declscope:shared
func (c *checker) calleeClosureWrites(mc *ssa.MakeClosure) []store.Written {
	// A closure's function is always a *ssa.Function.
	fn := mc.Fn.(*ssa.Function)
	s := c.summary(fn)
	var out []store.Written
	for j, b := range mc.Bindings {
		if i := len(fn.Params) + j; i < len(s.writes) {
			for _, p := range s.writes[i] {
				must := calleeWhole(p) && i < len(s.must) && s.must[i]
				out = append(out, store.Written{Val: b, Path: p, Must: must})
			}
		}
	}
	return out
}

// calleeSummary is the callee's summary, read from its body when the pass has
// one and from a fact otherwise. It is nil when neither exists.
//
//declscope:shared
func (c *checker) calleeSummary(cl callee) *summary {
	fn := cl.fn
	if fn != nil && fn.Blocks != nil {
		return c.summary(fn)
	}
	if cl.obj == nil {
		return nil
	}
	f := c.factOf(cl.obj)
	if f == nil {
		return nil
	}
	return &summary{flows: f.FlowsTo, logs: f.Logs, writes: f.Writes, must: f.Must, fields: f.FieldFlows}
}

// calleeFlows lists the inputs of a call that result idx may carry as a
// whole, and the memory below inputs that it is made from.
//
//declscope:shared
func (c *checker) calleeFlows(call *ssa.Call, idx int) ([]ssa.Value, []store.Written) {
	cl := resolveCallee(call.Common())
	if cl.builtin != nil {
		switch cl.builtin.Name() {
		case "append", "min", "max":
			return cl.inputs, nil
		case "ssa:wrapnilchk":
			return cl.inputs[:1], nil
		}
		return nil, nil
	}
	if cl.obj != nil {
		if known.Carries(cl.obj, idx) {
			return cl.inputs, nil
		}
		if known.Accessor(cl.obj) {
			return cl.inputs[:1], nil
		}
	}
	// Only flows and fields are read here, and a function of the pass has
	// them before its logs: a call back into one being summarized reads
	// them in full.
	var s *summary
	if cl.fn != nil && cl.fn.Blocks != nil {
		s = c.summaryFlows(cl.fn)
	} else {
		s = c.calleeSummary(cl)
	}
	if s != nil {
		var whole []ssa.Value
		for i, in := range cl.inputs {
			if i < len(s.flows) && idx < 64 && s.flows[i]&(1<<idx) != 0 {
				whole = append(whole, in)
			}
		}
		var fields []store.Written
		for _, ff := range s.fields {
			if ff.Out == idx && ff.In < len(cl.inputs) {
				fields = append(fields, store.Written{Val: cl.inputs[ff.In], Path: ff.Path})
			}
		}
		return whole, fields
	}
	return guessCalleeFlow(cl, call, idx), nil
}

// guessCalleeFlow is the fallback for a callee nothing is known about: an
// interface method, a function value, or a function without a body. An error
// result is taken to carry the error arguments, which is what a wrapping
// helper does.
func guessCalleeFlow(cl callee, call *ssa.Call, idx int) []ssa.Value {
	// idx is an Extract's index, which is always within the tuple.
	t := call.Type()
	if tup, ok := t.(*types.Tuple); ok {
		t = tup.At(idx).Type()
	}
	if !typeutil.IsError(t) {
		return nil
	}
	var out []ssa.Value
	for _, in := range cl.inputs {
		if calleeTakesError(in) {
			out = append(out, in)
		}
	}
	return out
}

// calleeTakesError reports whether v is an error, including one converted to a
// wider interface on its way into a call.
func calleeTakesError(v ssa.Value) bool {
	return typeutil.IsError(v.Type()) || typeutil.IsError(typeutil.Unbox(v).Type())
}
