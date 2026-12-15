// Package rt is what the oracle's generated programs run on (oracle_test.go).
// It is not part of errlogreturn: the oracle copies this file into a module
// of its own, next to the generated functions, and builds and runs that.
//
// A generated function calls c(), whose value nothing decides, and a function
// with a counted loop takes the counter's start as a parameter. Here each is a
// choice. Explore runs a function once for every sequence of choices that
// fits a budget of c() calls, and records what each run logged and returned.
package rt

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"
)

// Err is an error a run makes. Each has its own N: the inputs of the function
// that Explore runs are -1, -2 and so on, and mk() counts up from 1.
type Err struct{ N int }

func (Err) Error() string { return "error" }

// IntMin and IntMax bound the start of a counted loop. The generator's bounds
// and guards are 0 to 4, so a start from -1 to 5 enters a loop or not, and
// runs it up to six times.
const (
	IntMin = -1
	IntMax = 5
)

// MaxSteps bounds the calls and loop iterations of one run. A counter that
// steps away from its bound runs forever, and a helper may call itself
// whatever c() says, so a run past it is cut.
const MaxSteps = 256

// Driver calls one generated function with inputs error arguments, and picks
// its int arguments with Int.
type Driver struct {
	Inputs int
	Run    func(inputs []error)
}

// Report is what Explore found of one function.
type Report struct {
	Fn string `json:"fn"`
	// Runs is how many runs returned, and Cut how many ran out of c() calls or
	// steps. Only the runs that returned are read.
	Runs int `json:"runs"`
	Cut  int `json:"cut"`
	// Pairs are the log calls and returns, by line, such that some run logged
	// an error at the log call and then returned it at the return.
	Pairs [][2]int `json:"pairs"`
	// Reached are the lines of the log calls that some run reached.
	Reached []int `json:"reached"`
	// Logged and Returned count, for each input, the runs that logged it
	// somewhere, a callee included, and that returned it.
	Logged   []int `json:"logged"`
	Returned []int `json:"returned"`
}

type event struct{ line, id int }

type run struct {
	script, taken []int
	arity         []int
	calls, limit  int
	steps         int
	made          int
	logs          []event
	ret           *event
}

var cur *run

type cut struct{}

func (r *run) choose(n int, counted bool) int {
	if counted {
		r.calls++
		if r.calls > r.limit {
			panic(cut{})
		}
	}
	c := 0
	if i := len(r.taken); i < len(r.script) {
		c = r.script[i]
	}
	r.taken = append(r.taken, c)
	r.arity = append(r.arity, n)
	return c
}

func id(err error) int {
	if err == nil {
		return 0
	}
	return err.(Err).N
}

// C is a condition that the run takes either way. It counts against the
// budget.
func C() bool { return cur.choose(2, true) == 1 }

// Int is the start of a counted loop, from IntMin to IntMax.
func Int() int { return IntMin + cur.choose(IntMax-IntMin+1, false) }

// Mk makes a new error.
func Mk() error {
	cur.made++
	return Err{cur.made}
}

// Log records that the log call at line logged err.
func Log(line int, err error) { cur.logs = append(cur.logs, event{line, id(err)}) }

// Ret records that the return at line returned err. The function that
// Explore runs returns last, so the last record of a run is its return.
func Ret(line int, err error) { cur.ret = &event{line, id(err)} }

// Tick counts a call or an iteration of a loop.
func Tick() {
	cur.steps++
	if cur.steps > MaxSteps {
		panic(cut{})
	}
}

// runOne runs d on the script of r, and reports whether the run was cut.
func runOne(r *run, d Driver) (wasCut bool) {
	cur = r
	defer func() {
		cur = nil
		if v := recover(); v != nil {
			if _, ok := v.(cut); !ok {
				panic(v)
			}
			wasCut = true
		}
	}()
	inputs := make([]error, d.Inputs)
	for k := range inputs {
		inputs[k] = Err{-1 - k}
	}
	d.Run(inputs)
	return false
}

// Explore runs d once for every sequence of choices with at most limit c()
// calls, depth first.
func Explore(fn string, d Driver, limit int) Report {
	rep := Report{Fn: fn, Logged: make([]int, d.Inputs), Returned: make([]int, d.Inputs)}
	pairs := make(map[[2]int]bool)
	reached := make(map[int]bool)
	stack := [][]int{nil}
	for len(stack) > 0 {
		script := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		r := &run{script: script, limit: limit}
		wasCut := runOne(r, d)
		// Every choice past the script has its other values to try.
		for i := len(script); i < len(r.taken); i++ {
			for v := 1; v < r.arity[i]; v++ {
				stack = append(stack, append(slices.Clone(r.taken[:i]), v))
			}
		}
		if wasCut {
			rep.Cut++
			continue
		}
		if r.ret == nil {
			panic(fmt.Sprintf("%s returned without a record of its return", fn))
		}
		rep.Runs++
		for _, l := range r.logs {
			reached[l.line] = true
			if l.id != 0 && l.id == r.ret.id {
				pairs[[2]int{l.line, r.ret.line}] = true
			}
		}
		for k := range d.Inputs {
			if slices.ContainsFunc(r.logs, func(l event) bool { return l.id == -1-k }) {
				rep.Logged[k]++
			}
			if r.ret.id == -1-k {
				rep.Returned[k]++
			}
		}
	}
	for p := range pairs {
		rep.Pairs = append(rep.Pairs, p)
	}
	for l := range reached {
		rep.Reached = append(rep.Reached, l)
	}
	slices.Sort(rep.Reached)
	slices.SortFunc(rep.Pairs, func(a, b [2]int) int {
		if a[0] != b[0] {
			return a[0] - b[0]
		}
		return a[1] - b[1]
	})
	return rep
}

// Main runs, for each name on the command line after the budget, the driver
// of that name, and prints its report as a line of JSON.
func Main(drivers map[string]Driver) {
	limit := 0
	if _, err := fmt.Sscan(os.Args[1], &limit); err != nil {
		panic(err)
	}
	enc := json.NewEncoder(os.Stdout)
	for _, name := range os.Args[2:] {
		d, ok := drivers[name]
		if !ok {
			panic("no driver " + name)
		}
		if err := enc.Encode(Explore(name, d, limit)); err != nil {
			panic(err)
		}
	}
}
