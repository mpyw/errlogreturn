// Package wprobe holds the helpers of #68: each writes the memory of its caller
// through a shape that summaryWrites must list, so the caller that logs the
// error stored there, hands the memory over, and returns it is silent. A write
// through a variable stored one input and then another, and through an interface
// stored in a local struct are still missed, and their callers are still
// reported.
package wprobe

import (
	"errors"
	"log"
)

func do() error { return errors.New("x") }
func c() bool   { return len(log.Prefix()) > 0 }

type T struct {
	err  error
	next *T
}

// phi: a write through a merge of two inputs.
func phiW(p, q *T) { // want phiW:`^writes p0\.0, writes p1\.0$`
	x := p
	if c() {
		x = q
	}
	x.err = nil
}

func phiCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err)
	phiW(&t, &u)
	return t.err
}

// phi of a φ-node: two merges in a row.
func phi2W(p, q, r *T) { // want phi2W:`^writes p0\.1\.\*\.0, writes p1\.1\.\*\.0, writes p2\.1\.\*\.0$`
	x := p
	if c() {
		x = q
	}
	if c() {
		x = r
	}
	x.next.err = nil
}

func phi2Caller() error {
	var t T
	t.next = &T{err: do()}
	log.Println(t.next.err)
	phi2W(&T{}, &t, &T{})
	return t.next.err
}

// phi writes a field the caller does not read.
func phiNextW(p, q *T) { // want phiNextW:`^writes p0\.1, writes p1\.1$`
	x := p
	if c() {
		x = q
	}
	x.next = nil
}

func phiNextCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	phiNextW(&t, &u)
	return t.err
}

// a loop that steps a pointer: the φ-node of x reads itself, which is not
// followed, so only p.err is listed. Still missed.
func loopW(p *T) { // want loopW:`^writes p0\.0$`
	for x := p; x != nil; x = x.next {
		x.err = nil
	}
}

func loopCaller() error {
	var t T
	t.next = &T{err: do()}
	log.Println(t.next.err) // want `error is logged here`
	loopW(&t)
	return t.next.err
}

// alias: a variable that holds one input and then another is the last input
// stored to it alone (alias_miss). Still missed.
func aliasW(p, q *T) { // want aliasW:`^writes p1\.0$`
	x := p
	if c() {
		x = q
	}
	pp := &x
	(*pp).err = nil
}

func aliasCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	aliasW(&t, &u)
	return t.err
}

// interface swapped in recursion.
func swapW(a, b any) { // want swapW:`^writes p0\.0, writes p1\.0$`
	if c() {
		swapW(b, a)
		return
	}
	a.(*T).err = nil
}

func swapCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err)
	swapW(&u, &t)
	return t.err
}

// swapW writes another field than the caller reads.
func swapNextCaller() error {
	var t, u T
	t.next = &T{err: do()}
	log.Println(t.next.err) // want `error is logged here`
	swapW(&u, &t)
	return t.next.err
}

// interface swapped in mutual recursion: whichever of the two is summarized
// first, the other reads it before it is done.
func pingW(a, b any) { // want pingW:`^writes p0\.0, writes p1\.0$`
	pongW(b, a)
}

func pongW(a, b any) { // want pongW:`^writes p0\.0, writes p1\.0$`
	if c() {
		pingW(a, b)
		return
	}
	a.(*T).err = nil
}

func pingCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err)
	pingW(&t, &u)
	return t.err
}

func pongCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err)
	pongW(&u, &t)
	return t.err
}

// three interfaces turned in a cycle of three functions, entered from a fourth.
func turnW(a, b, d any) { turn1W(a, b, d) } // want turnW:`^writes p0\.0, writes p1\.0, writes p2\.0$`

func turn1W(a, b, d any) { turn2W(b, d, a) } // want turn1W:`^writes p0\.0, writes p1\.0, writes p2\.0$`

func turn2W(a, b, d any) { turn3W(a, b, d) } // want turn2W:`^writes p0\.0, writes p1\.0, writes p2\.0$`

func turn3W(a, b, d any) { // want turn3W:`^writes p0\.0, writes p1\.0, writes p2\.0$`
	if c() {
		turn1W(a, b, d)
		return
	}
	a.(*T).err = nil
}

func turnCaller() error {
	var t, u, v T
	t.err = do()
	log.Println(t.err)
	turnW(&t, &u, &v)
	return t.err
}

// the same swap in a recursion that only reads writes nothing.
func swapR(a, b any) bool {
	if c() {
		return swapR(b, a)
	}
	return a.(*T).err == nil
}

func swapReadCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	swapR(&u, &t)
	return t.err
}

// N is a node with a field that the recursions below do not write.
type N struct {
	err, kept, tag error
	next           *N
}

// a recursion that steps down through an interface: each level adds a path, up
// to the longest path of a memory read.
func downW(a any) { // want downW:`^writes p0\.0, writes p0\.3\.\*\.0, writes p0\.3\.\*\.3\.\*\.0, writes p0\.3\.\*\.3\.\*\.3\.\*\.0, writes p0\.3\.\*\.3\.\*\.3\.\*\.3\.\*$`
	n := a.(*N)
	n.err = nil
	if n.next != nil {
		downW(n.next)
	}
}

func downCaller() error {
	var t N
	t.next = &N{next: &N{err: do()}}
	log.Println(t.next.next.err)
	downW(&t)
	return t.next.next.err
}

func downKeptCaller(n *N) error { // want downKeptCaller:`^carries p0\.3\.\*\.1→r0, writes p0\.0, writes p0\.3\.\*\.0`
	log.Println(n.next.kept) // want `error is logged here`
	downW(n)
	return n.next.kept
}

// the same with a node of its own: a write through a pointer held in memory may
// reach any variable whose address was stored, so the report is given up, as it
// is for a helper that writes n.next.err with no recursion.
func downOwnCaller() error {
	var t N
	t.next = &N{kept: do()}
	log.Println(t.next.kept)
	downW(&t)
	return t.next.kept
}

func stepW(n *N) { n.next.err = nil } // want stepW:`^writes p0\.3\.\*\.0$`

func stepOwnCaller() error {
	var t N
	t.next = &N{kept: do()}
	log.Println(t.next.kept)
	stepW(&t)
	return t.next.kept
}

// one that writes two fields reaches more paths than summaryMaxPaths keeps, and
// is taken to write everything below the third pointer it steps to. What it
// leaves alone above that stays apart.
func down2W(a any) { // want down2W:`^writes p0\.0, writes p0\.2, writes p0\.3\.\*\.0, writes p0\.3\.\*\.2, writes p0\.3\.\*\.3\.\*\.0, writes p0\.3\.\*\.3\.\*\.2, writes p0\.3\.\*\.3\.\*\.3\.\*$`
	n := a.(*N)
	n.err = nil
	n.tag = nil
	if n.next != nil {
		down2W(n.next)
	}
}

func down2Caller() error {
	var t N
	t.next = &N{next: &N{err: do()}}
	log.Println(t.next.next.err)
	down2W(&t)
	return t.next.next.err
}

func down2KeptCaller(n *N) error { // want down2KeptCaller:`^carries p0\.3\.\*\.1→r0, writes p0\.0`
	log.Println(n.next.kept) // want `error is logged here`
	down2W(n)
	return n.next.kept
}

// accessor result.
func inner(p *T) *T { return p }           // want inner:`^carries p0→r0$`
func accW(p *T)     { inner(p).err = nil } // want accW:`^writes p0\.0$`

func accCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	accW(&t)
	return t.err
}

// accessor of a loaded pointer, in a tuple, on one of two returns.
func nextOf(p *T) (*T, bool) { // want nextOf:`^carries p0\.1→r0$`
	if c() {
		return nil, false
	}
	return p.next, true
}

func accNextW(p *T) { // want accNextW:`^writes p0\.1\.\*\.0$`
	n, _ := nextOf(p)
	n.err = nil
}

func accNextCaller() error {
	var t T
	t.next = &T{err: do()}
	log.Println(t.next.err)
	accNextW(&t)
	return t.next.err
}

func accNextOwnCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	accNextW(&t)
	return t.err
}

// a returned pointer handed on to a function that writes through it.
func accPassW(p *T) { directW(inner(p)) } // want accPassW:`^writes p0\.0$`

func accPassCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	accPassW(&t)
	return t.err
}

// append over a slice.
func appW(s []error) { _ = append(s[:0], nil) } // want appW:`^writes p0\.\[\]$`

func appCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	appW(errs)
	return errs[0]
}

// append over a slice of another type.
type appList []error

func appListW(s []error) { _ = append(appList(s[:0]), nil) } // want appListW:`^writes p0\.\[\]$`

func appListCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	appListW(errs)
	return errs[0]
}

// append in the function that logs.
func appLocal() error {
	errs := []error{do()}
	log.Println(errs[0])
	_ = append(errs[:0], nil)
	return errs[0]
}

// append in a loop over the slice it filters.
func appFilterW(s []error) { // want appFilterW:`^writes p0\.\[\]$`
	out := s[:0]
	for _, e := range s {
		if c() {
			out = append(out, e)
		}
	}
}

func appFilterCaller() error {
	errs := []error{do(), do()}
	log.Println(errs[0])
	appFilterW(errs)
	return errs[0]
}

// append to a slice with no room, or that was not cut, writes no element that
// the caller holds.
func appCopyW(s []error) {
	n := len(s)
	_ = append(s[:n:n], nil)
	_ = append(s[1:], nil)
	_ = append(make([]error, 1, 4), nil)
}

func appCopyCaller() error {
	errs := []error{do()}
	log.Println(errs[0]) // want `error is logged here`
	appCopyW(errs)
	return errs[0]
}

// control: a direct write.
func directW(p *T) { p.err = nil } // want directW:`^writes p0\.0$`

func directCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	directW(&t)
	return t.err
}

// an interface stored into a local field and written through: missed
// (ifaceStore_miss).
func ifStoreW(e any) {
	var s struct{ v any }
	s.v = e
	s.v.(*T).err = nil
}

func ifStoreCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	ifStoreW(&t)
	return t.err
}

// an interface stored into a local field and written through at another
// field: missed as well.
func ifStoreNextW(e any) {
	var s struct{ v any }
	s.v = e
	s.v.(*T).next = nil
}

func ifStoreNextCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	ifStoreNextW(&t)
	return t.err
}

// a pointer stored into a local field and written through: lost, so written.
func ptrStoreW(p *T) { // want ptrStoreW:`^writes p0$`
	var s struct{ v *T }
	s.v = p
	s.v.err = nil
}

func ptrStoreCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	ptrStoreW(&t)
	return t.err
}
