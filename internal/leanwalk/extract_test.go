//go:build leanmodel

package leanwalk

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The extractor from the SSA of a generated function to the Lean model's
// program. It reads the CFG that Go built, so the model is run on the real
// shape of a φ-node and a block, and nothing here guesses how source becomes
// SSA. It fails on anything it does not know, and never skips a function.

// extractPhi is a φ-node of the model's program: dst takes the operand of the
// edge a block was entered by.
type extractPhi struct {
	Dst   int      `json:"dst"`
	Edges [][2]int `json:"edges"`
}

// extractCounter is a numeric φ-node of a loop head, which the loop rule reads. Each
// edge is [predecessor, "const" or "add", number].
type extractCounter struct {
	Dst   int      `json:"dst"`
	Edges [][3]any `json:"edges"`
}

// extractBlock is a block of the model's program. Cond is the counter comparison that
// decides the branch ending the block, when one does.
type extractBlock struct {
	Phis     []extractPhi     `json:"phis"`
	Body     []map[string]any `json:"body"`
	Term     map[string]any   `json:"term"`
	Cond     map[string]any   `json:"cond,omitempty"`
	Counters []extractCounter `json:"counters,omitempty"`
}

// extractProg is the model's program.
//
//declscope:shared // summary_test.go reads whether a helper keeps a call result
type extractProg struct {
	Blocks []extractBlock `json:"blocks"`
}

// extractSite is where a log call sits in the model's program.
//
//declscope:shared // lean_test.go reads the model's sites with it
type extractSite struct {
	block, index int
}

// extracted is a function as the model sees it, with the source lines of the
// places the model names.
//
//declscope:shared // lean_test.go asks the model about it, and floor_test.go counts its shapes
type extracted struct {
	prog extractProg
	// back lists the edges that go back to a block no later than their own in
	// reverse postorder: the back edges of the loops.
	back map[[2]int]bool
	// logLine maps each log call of the program to its source line, and logArg
	// to the value it logs.
	logLine map[extractSite]int
	logArg  map[extractSite]int
	// retLine maps each block that returns to the line of its return.
	retLine map[int]int
	// inputs are the names of the error parameters, in order: the inputs
	// whose summary the model is asked about.
	inputs []int
	// asks lists the helpers the function calls, itself included, in the order the analyzer
	// meets the calls: the blocks in the order Go built them, and each block in order.
	asks []int
}

// extractError is raised for a function the extractor cannot translate.
type extractError struct {
	fn  *ssa.Function
	msg string
}

func (e extractError) Error() string { return fmt.Sprintf("%s: %s", e.fn.Name(), e.msg) }

// extractFunc translates fn, or returns an extractError.
//
//declscope:shared // lean_test.go extracts every generated function
func extractFunc(fset *token.FileSet, fn *ssa.Function) (ex extracted, err error) {
	return extractFuncIn(fset, fn, 0)
}

// extractFuncIn translates fn as a function of a cluster whose first helper is numbered base in
// the package: the helpers it calls are numbered from 0 in the model's system.
//
//declscope:shared // summary_test.go extracts each helper of a cluster
func extractFuncIn(fset *token.FileSet, fn *ssa.Function, base int) (ex extracted, err error) {
	fail := func(format string, args ...any) {
		panic(extractError{fn, fmt.Sprintf(format, args...)})
	}
	defer func() {
		if r := recover(); r != nil {
			e, ok := r.(extractError)
			if !ok {
				panic(r)
			}
			err = e
		}
	}()

	order := extractOrder(fn, fail)
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if call, ok := in.(*ssa.Call); ok {
				if kind, k := extractCallee(call, fail); kind == "fn" {
					ex.asks = append(ex.asks, k-base)
				}
			}
		}
	}
	number := make(map[*ssa.BasicBlock]int, len(order))
	for i, b := range order {
		number[b] = i
	}
	if len(order[0].Preds) > 0 {
		fail("the entry block is entered again: a loop at the start of the function")
	}
	ex.back = make(map[[2]int]bool)
	for _, b := range order {
		for _, s := range b.Succs {
			if number[s] <= number[b] {
				ex.back[[2]int{number[b], number[s]}] = true
			}
		}
		if b != order[0] && len(b.Preds) == 0 {
			fail("block %d has no predecessor", number[b])
		}
	}

	// Every error the program names gets an id: a parameter, a call to mk, a
	// call of a helper whose result is used, or a φ-node.
	ids := make(map[ssa.Value]int)
	next := 1
	name := func(v ssa.Value) {
		ids[v] = next
		next++
	}
	// counters are the numeric φ-nodes and the parameters a counter starts
	// from. They are numbers, not errors, and have ids of their own. A loop
	// whose step never runs has no φ-node: its test reads the parameter.
	counters := make(map[ssa.Value]int)
	for _, p := range fn.Params {
		switch {
		case extractIsError(p.Type()):
			name(p)
			ex.inputs = append(ex.inputs, ids[p])
		case extractIsInt(p.Type()) && extractIsStart(p):
			// The number a counter starts from: not an error, and no constant.
			counters[p] = next
			next++
		default:
			fail("parameter %s is not an error", p.Name())
		}
	}
	for _, b := range order {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Phi:
				if extractIsInt(in.Type()) {
					counters[ssa.Value(in)] = next
					next++
					continue
				}
				if !extractIsError(in.Type()) {
					fail("a φ-node of type %s", in.Type())
				}
				name(in)
			case *ssa.Call:
				if kind, _ := extractCallee(in, fail); kind == "mk" || kind == "fn" && len(*in.Referrers()) > 0 {
					name(in)
				}
			}
		}
	}
	operand := func(v ssa.Value) int {
		id, ok := ids[v]
		if !ok {
			fail("operand %s (%T) is not a parameter, a call to mk or a helper, or a φ-node", v.Name(), v)
		}
		return id
	}

	ex.logLine = make(map[extractSite]int)
	ex.logArg = make(map[extractSite]int)
	ex.retLine = make(map[int]int)
	for bi, b := range order {
		blk := extractBlock{Phis: []extractPhi{}, Body: []map[string]any{}}
		if bi == 0 {
			for _, p := range fn.Params {
				if id, ok := ids[p]; ok {
					blk.Body = append(blk.Body, map[string]any{"call": id})
				}
			}
		}
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Phi:
				if len(in.Edges) != len(b.Preds) {
					fail("a φ-node has %d edges for %d predecessors", len(in.Edges), len(b.Preds))
				}
				if id, ok := counters[ssa.Value(in)]; ok {
					blk.Counters = append(blk.Counters, extractCounterOf(in, id, b, number, fail))
					continue
				}
				phi := extractPhi{Dst: ids[in]}
				for i, e := range in.Edges {
					if k, ok := e.(*ssa.Const); ok && k.IsNil() {
						fail("a φ-node of block %d has a nil operand", bi)
					}
					phi.Edges = append(phi.Edges, [2]int{number[b.Preds[i]], operand(e)})
				}
				blk.Phis = append(blk.Phis, phi)
			case *ssa.Call:
				kind, k := extractCallee(in, fail)
				switch kind {
				case "mk":
					blk.Body = append(blk.Body, map[string]any{"call": ids[in]})
				case "fn":
					args := make([]int, len(in.Call.Args))
					for i, a := range in.Call.Args {
						args[i] = operand(a)
					}
					call := map[string]any{"g": k - base, "args": args}
					if id, ok := ids[in]; ok {
						call["dst"] = id
					}
					blk.Body = append(blk.Body, map[string]any{"callFn": call})
				case "sink":
					if len(in.Call.Args) != 1 {
						fail("a call to sink has %d arguments", len(in.Call.Args))
					}
					site := extractSite{bi, len(blk.Body)}
					arg := operand(in.Call.Args[0])
					ex.logLine[site] = fset.Position(in.Pos()).Line
					ex.logArg[site] = arg
					blk.Body = append(blk.Body, map[string]any{"log": arg})
				}
			case *ssa.BinOp:
				// A counter's step or a comparison of it: read where it is used.
				if !extractIsInt(in.X.Type()) && !extractIsBool(in.Type()) {
					fail("block %d holds a %s of %s", bi, in.Op, in.X.Type())
				}
			case *ssa.If:
				if len(b.Succs) != 2 || b.Succs[0] == b.Succs[1] {
					fail("block %d branches to one block twice", bi)
				}
				blk.Term = map[string]any{"branch": []int{number[b.Succs[0]], number[b.Succs[1]]}}
				blk.Cond = extractCond(in.Cond, counters, ids, fail)
			case *ssa.Jump:
				blk.Term = map[string]any{"jump": number[b.Succs[0]]}
			case *ssa.Return:
				if len(in.Results) != 1 {
					fail("a return of %d results", len(in.Results))
				}
				if k, ok := in.Results[0].(*ssa.Const); ok && k.IsNil() {
					blk.Term = map[string]any{"ret": nil}
				} else {
					blk.Term = map[string]any{"ret": operand(in.Results[0])}
				}
				ex.retLine[bi] = fset.Position(in.Pos()).Line
			default:
				fail("block %d holds a %T, which the extractor does not know", bi, in)
			}
		}
		if blk.Term == nil {
			fail("block %d has no terminator", bi)
		}
		ex.prog.Blocks = append(ex.prog.Blocks, blk)
	}
	return ex, nil
}

// extractCounterOf reads a numeric φ-node: a constant on an edge from outside the loop, and
// the counter plus a constant on an edge from inside it.
func extractCounterOf(phi *ssa.Phi, id int, b *ssa.BasicBlock, number map[*ssa.BasicBlock]int, fail func(string, ...any)) extractCounter {
	c := extractCounter{Dst: id}
	for i, e := range phi.Edges {
		pred := number[b.Preds[i]]
		if k, ok := extractConst(e); ok {
			c.Edges = append(c.Edges, [3]any{pred, "const", k})
			continue
		}
		if p, ok := e.(*ssa.Parameter); ok && extractIsStart(p) {
			c.Edges = append(c.Edges, [3]any{pred, "free", 0})
			continue
		}
		base, off, ok := extractLinear(e)
		if !ok || base != ssa.Value(phi) {
			fail("a counter operand %s is neither a constant, s, nor the counter plus a constant", e.Name())
		}
		c.Edges = append(c.Edges, [3]any{pred, "add", off})
	}
	return c
}

// extractIsStart reports whether p is one of the int parameters s0, s1 and so on that
// the generator starts a counter from.
func extractIsStart(p *ssa.Parameter) bool {
	n := p.Name()
	if len(n) < 2 || n[0] != 's' {
		return false
	}
	for _, r := range n[1:] {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}

// extractConst reads an integer constant.
func extractConst(v ssa.Value) (int64, bool) {
	k, ok := v.(*ssa.Const)
	if !ok || k.Value == nil || k.Value.Kind() != constant.Int {
		return 0, false
	}
	n, exact := constant.Int64Val(k.Value)
	return n, exact
}

// extractLinear reads v as a value plus a constant: base is nil for a constant alone.
func extractLinear(v ssa.Value) (base ssa.Value, off int64, ok bool) {
	if k, isConst := extractConst(v); isConst {
		return nil, k, true
	}
	b, isBin := v.(*ssa.BinOp)
	if !isBin || (b.Op != token.ADD && b.Op != token.SUB) {
		return v, 0, true
	}
	if k, isConst := extractConst(b.Y); isConst {
		if b.Op == token.SUB {
			k = -k
		}
		return b.X, k, true
	}
	if k, isConst := extractConst(b.X); isConst && b.Op == token.ADD {
		return b.Y, k, true
	}
	return v, 0, true
}

// extractCond reads the condition of a branch. A comparison of an error with nil is
// {"nil": [error, yesIsNil]}, whatever the error is: the model reads it only when the error
// is an input. A comparison of a counter, or of the parameter a counter starts from, plus a
// constant, with a constant is {"cmp": [counter, op, k]}. A comparison of arithmetic on a counter, such
// as i%2 == 0, is {"hard": counter}: the rule reads that it uses the counter and not its
// value. A condition that does not use a counter is nothing the model reads. Any other
// use of a counter is a shape the model does not have, and fails.
func extractCond(cond ssa.Value, counters map[ssa.Value]int, ids map[ssa.Value]int, fail func(string, ...any)) map[string]any {
	if c := extractNil(cond, ids); c != nil {
		return c
	}
	reads := extractReads(cond, counters, make(map[ssa.Value]bool))
	if reads == nil {
		return nil
	}
	cmp, ok := cond.(*ssa.BinOp)
	if !ok {
		fail("a branch on %T reads a counter, which the model reads only in a comparison", cond)
	}
	ops := map[token.Token]string{token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge"}
	flip := map[string]string{"eq": "eq", "ne": "ne", "lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}
	op, ok := ops[cmp.Op]
	if !ok {
		fail("a branch on %s reads a counter", cmp.Op)
	}
	lb, lo, _ := extractLinear(cmp.X)
	rb, ro, _ := extractLinear(cmp.Y)
	l, r := counters[lb], counters[rb]
	switch {
	case l != 0 && rb == nil:
		return map[string]any{"cmp": []any{l, op, ro - lo}}
	case r != 0 && lb == nil:
		return map[string]any{"cmp": []any{r, flip[op], lo - ro}}
	case l != 0 || r != 0:
		fail("a comparison of a counter with something that is not a constant")
	}
	return map[string]any{"hard": counters[reads]}
}

// extractNil reads `x == nil` and `x != nil` of an error the model names. The branch's
// first successor is the one where the comparison holds, so for `x == nil` it is the nil side.
func extractNil(cond ssa.Value, ids map[ssa.Value]int) map[string]any {
	b, ok := cond.(*ssa.BinOp)
	if !ok || (b.Op != token.EQL && b.Op != token.NEQ) {
		return nil
	}
	isNil := func(v ssa.Value) bool {
		k, ok := v.(*ssa.Const)
		return ok && k.IsNil()
	}
	x := b.X
	switch {
	case isNil(b.Y):
	case isNil(b.X):
		x = b.Y
	default:
		return nil
	}
	id, ok := ids[x]
	if !ok {
		return nil
	}
	return map[string]any{"nil": []any{id, b.Op == token.EQL}}
}

// extractReads returns a counter that v is computed from, through arithmetic and comparisons.
func extractReads(v ssa.Value, counters map[ssa.Value]int, seen map[ssa.Value]bool) ssa.Value {
	if counters[v] != 0 {
		return v
	}
	if seen[v] {
		return nil
	}
	seen[v] = true
	switch x := v.(type) {
	case *ssa.BinOp:
		if p := extractReads(x.X, counters, seen); p != nil {
			return p
		}
		return extractReads(x.Y, counters, seen)
	case *ssa.UnOp:
		if x.Op != token.MUL && x.Op != token.ARROW {
			return extractReads(x.X, counters, seen)
		}
	case *ssa.Convert:
		return extractReads(x.X, counters, seen)
	case *ssa.ChangeType:
		return extractReads(x.X, counters, seen)
	}
	return nil
}

// extractIsInt reports whether t is an integer type.
func extractIsInt(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

// extractIsBool reports whether t is a boolean type.
func extractIsBool(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// extractOrder lists the blocks of fn in reverse postorder from the entry. For
// an acyclic function that is an order in which every edge goes forward; with
// loops, only the back edges go the other way. It fails when a block is not
// reached from the entry.
func extractOrder(fn *ssa.Function, fail func(string, ...any)) []*ssa.BasicBlock {
	if len(fn.Blocks) == 0 {
		fail("the function has no body")
	}
	if fn.Recover != nil {
		fail("the function has a recover block")
	}
	var post []*ssa.BasicBlock
	seen := make(map[*ssa.BasicBlock]bool)
	var visit func(b *ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		seen[b] = true
		for _, s := range b.Succs {
			if !seen[s] {
				visit(s)
			}
		}
		post = append(post, b)
	}
	visit(fn.Blocks[0])
	if len(post) != len(fn.Blocks) {
		fail("%d of %d blocks are reached from the entry", len(post), len(fn.Blocks))
	}
	slices.Reverse(post)
	return post
}

// extractCallee names the generated function a call calls: mk, sink, c, or fn for a helper of the
// package, which has the number k from its name, fn itself included. It fails for any other call.
func extractCallee(call *ssa.Call, fail func(string, ...any)) (kind string, k int) {
	f, ok := call.Call.Value.(*ssa.Function)
	if !ok || call.Call.IsInvoke() || f.Pkg == nil || f.Pkg.Pkg.Name() != "gen" {
		fail("a call to %s, which is not mk, sink, c or a helper", call.Call.Value)
	}
	switch f.Name() {
	case "mk", "sink", "c":
		return f.Name(), 0
	}
	n, err := strconv.Atoi(strings.TrimPrefix(f.Name(), "f"))
	if err != nil || !strings.HasPrefix(f.Name(), "f") {
		fail("a call to %s, which is not mk, sink, c or a helper", f.Name())
	}
	return "fn", n
}

// extractIsError reports whether t is the type error.
func extractIsError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}
