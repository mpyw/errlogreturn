// Package aliaswrites holds the helpers a review of #68 found read as writes
// they do not make: a variable reassigned from one input to another, a cursor
// that a closure captures and steps up, and local memory read back. Each
// caller logs an error in memory it hands the helper and returns it, and the
// helper does not write that error, so the caller is reported. W1 is also
// alias_miss: a variable stored one input and then another is the last alone,
// whether or not a branch skips the second store.
package aliaswrites

import (
	"errors"
	"log"
)

func mk() error { return errors.New("x") }
func c() bool   { return len(log.Prefix()) > 0 }

type T struct {
	err    error
	parent *T
}

// W1: captured variable holds p, then q; only q is written.
func reuseC(p, q *T) { // want reuseC:`^writes p1\.0$`
	x := p
	f := func() { _ = x }
	f()
	x = q
	x.err = nil
}

func callerW1() error {
	a := &T{err: mk()}
	b := &T{}
	log.Println(a.err) // want "error is logged here"
	reuseC(a, b)
	return a.err
}

// W2: cursor captured by a closure, walking up; reads only.
func walk(p *T) int {
	n := 0
	cur := p
	f := func() { _ = cur.err }
	for cur != nil {
		f()
		n++
		cur = cur.parent
	}
	return n
}

func callerW2() error {
	t := &T{parent: &T{err: mk()}}
	log.Println(t.parent.err) // want "error is logged here"
	walk(t)
	return t.parent.err
}

// W3: local struct with two inputs at different fields; only b written.
func twoFields(p, q *T) { // want twoFields:`^writes p0, writes p1$`
	var s struct{ a, b *T }
	ps := &s
	ps.a = p
	ps.b = q
	ps.b.err = nil
}

func callerW3() error {
	a := &T{err: mk()}
	log.Println(a.err)
	twoFields(a, &T{})
	return a.err
}

// W4: local array of two inputs; only index 1 written.
func twoIdx(p, q *T) { // want twoIdx:`^writes p0, writes p1$`
	var arr [2]*T
	pa := &arr
	pa[0] = p
	pa[1] = q
	pa[1].err = nil
}

func callerW4() error {
	a := &T{err: mk()}
	log.Println(a.err)
	twoIdx(a, &T{})
	return a.err
}

// W5: local struct of interfaces; only b written. An interface stored in a
// local struct is no copy of the input, so the write is missed
// (ifaceStore_miss) and the caller is reported either way.
func twoIface(p, q any) {
	var s struct{ a, b any }
	ps := &s
	ps.a = p
	ps.b = q
	ps.b.(*T).err = nil
}

func callerW5() error {
	a := &T{err: mk()}
	log.Println(a.err) // want "error is logged here"
	twoIface(a, &T{})
	return a.err
}

// W6: φ of p and a fresh T; writes p.err on one path (true write).
func phiFresh(p *T) { // want phiFresh:`^writes p0\.0$`
	x := p
	if c() {
		x = &T{}
	}
	x.err = nil
}

func callerW6() error {
	a := &T{err: mk()}
	log.Println(a.err)
	phiFresh(a)
	return a.err
}

// W7: φ of p.parent and p; writes x.parent.err? Only reads x.err.
func phiRead(p *T) error { // want phiRead:`^sometimes carries p0→r0$`
	x := p
	if c() {
		x = p.parent
	}
	return x.err
}

func callerW7() error {
	a := &T{err: mk()}
	log.Println(a.err) // want "error is logged here"
	phiRead(a)
	return a.err
}

// W8: φ over a loop; writes only the last node's parent pointer, not err.
func last(p *T) { // want last:`^writes p0\.1$`
	x := p
	for x.parent != nil {
		x = x.parent
	}
	x.parent = nil
}

func callerW8() error {
	a := &T{err: mk()}
	log.Println(a.err) // want "error is logged here"
	last(a)
	return a.err
}

// W9: input stored to local any, read back, passed to fmt-free reader.
func readBack(p *T) error { // want readBack:`^writes p0$`
	var s struct{ v any }
	s.v = p
	ps := &s
	return ps.v.(*T).err
}

func callerW9() error {
	a := &T{err: mk()}
	log.Println(a.err)
	readBack(a)
	return a.err
}

// W10: alias variable stores a derived pointer and only reads it.
func derived(p *T) error { // want derived:`^carries p0\.1\.\*\.0→r0$`
	x := p
	px := &x
	*px = p.parent
	return (*px).err
}

func callerW10() error {
	t := &T{parent: &T{err: mk()}}
	log.Println(t.parent.err) // want "error is logged here"
	derived(t)
	return t.parent.err
}

// W11: φ between two params; write parent only.
func phiParent(p, q *T) { // want phiParent:`^writes p0\.1, writes p1\.1$`
	x := p
	if c() {
		x = q
	}
	x.parent = nil
}

func callerW11() error {
	a := &T{err: mk()}
	log.Println(a.err) // want "error is logged here"
	phiParent(a, &T{})
	return a.err
}

// W12: φ of an input and an alias load.
func phiAlias(p, q *T) { // want phiAlias:`^writes p0\.1, writes p1\.1$`
	y := q
	py := &y
	x := p
	if c() {
		x = *py
	}
	x.parent = nil
}

func callerW12() error {
	a := &T{err: mk()}
	log.Println(a.err) // want "error is logged here"
	phiAlias(a, &T{})
	return a.err
}

// W13: an interface stored in a local struct, overwritten by a fresh T, and
// written through: e is not written (q74b review of #68). Read as on main,
// an interface stored in a local struct writes nothing.
type ibox struct{ v any }

func overwriteFresh(e any) {
	var s ibox
	s.v = e
	s.v = &T{}
	s.v.(*T).err = nil
	_ = &s
}

func callerW13() error {
	t := &T{err: mk()}
	log.Println(t.err) // want "error is logged here"
	overwriteFresh(t)
	return t.err
}

// W14: the same, overwritten by what a function value returns.
func overwriteCall(e any, f func() any) {
	var s ibox
	s.v = e
	s.v = f()
	s.v.(*T).err = nil
	_ = &s
}

func callerW14() error {
	t := &T{err: mk()}
	log.Println(t.err) // want "error is logged here"
	overwriteCall(t, func() any { return &T{} })
	return t.err
}
