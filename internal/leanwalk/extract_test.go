//go:build leanmodel

package leanwalk

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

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

// extractBlock is a block of the model's program.
type extractBlock struct {
	Phis []extractPhi     `json:"phis"`
	Body []map[string]int `json:"body"`
	Term map[string]any   `json:"term"`
}

// extractProg is the model's program.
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

	// Every error the program names gets an id: a parameter, a call to mk, or
	// a φ-node.
	ids := make(map[ssa.Value]int)
	next := 1
	name := func(v ssa.Value) {
		ids[v] = next
		next++
	}
	for _, p := range fn.Params {
		if !extractIsError(p.Type()) {
			fail("parameter %s is not an error", p.Name())
		}
		name(p)
	}
	for _, b := range order {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Phi:
				if !extractIsError(in.Type()) {
					fail("a φ-node of type %s", in.Type())
				}
				name(in)
			case *ssa.Call:
				if extractCallee(in, fail) == "mk" {
					name(in)
				}
			}
		}
	}
	operand := func(v ssa.Value) int {
		id, ok := ids[v]
		if !ok {
			fail("operand %s (%T) is not a parameter, a call to mk or a φ-node", v.Name(), v)
		}
		return id
	}

	ex.logLine = make(map[extractSite]int)
	ex.logArg = make(map[extractSite]int)
	ex.retLine = make(map[int]int)
	for bi, b := range order {
		blk := extractBlock{Phis: []extractPhi{}, Body: []map[string]int{}}
		if bi == 0 {
			for _, p := range fn.Params {
				blk.Body = append(blk.Body, map[string]int{"call": ids[p]})
			}
		}
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Phi:
				if len(in.Edges) != len(b.Preds) {
					fail("a φ-node has %d edges for %d predecessors", len(in.Edges), len(b.Preds))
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
				switch extractCallee(in, fail) {
				case "mk":
					blk.Body = append(blk.Body, map[string]int{"call": ids[in]})
				case "sink":
					if len(in.Call.Args) != 1 {
						fail("a call to sink has %d arguments", len(in.Call.Args))
					}
					site := extractSite{bi, len(blk.Body)}
					arg := operand(in.Call.Args[0])
					ex.logLine[site] = fset.Position(in.Pos()).Line
					ex.logArg[site] = arg
					blk.Body = append(blk.Body, map[string]int{"log": arg})
				}
			case *ssa.If:
				if len(b.Succs) != 2 || b.Succs[0] == b.Succs[1] {
					fail("block %d branches to one block twice", bi)
				}
				blk.Term = map[string]any{"branch": []int{number[b.Succs[0]], number[b.Succs[1]]}}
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

// extractCallee names the generated function a call calls: mk, sink or c. It
// fails for any other call.
func extractCallee(call *ssa.Call, fail func(string, ...any)) string {
	f, ok := call.Call.Value.(*ssa.Function)
	if !ok || call.Call.IsInvoke() || f.Pkg == nil || f.Pkg.Pkg.Name() != "gen" {
		fail("a call to %s, which is not mk, sink or c", call.Call.Value)
	}
	switch f.Name() {
	case "mk", "sink", "c":
		return f.Name()
	}
	fail("a call to %s, which is not mk, sink or c", f.Name())
	return ""
}

// extractIsError reports whether t is the type error.
func extractIsError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}
