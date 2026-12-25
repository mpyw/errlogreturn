// Package r68 holds the helpers a review of an earlier fix of #68 found it
// read as writes: none writes the error its caller logs and returns, so the
// caller is reported, unless a comment says why not.
package r68

import (
	"errors"
	"fmt"
	"log"
)

func mk() error { return errors.New("x") }

type T struct {
	err    error
	parent *T
}

// A fresh T that points to p.
func wrapT(p *T) *T { return &T{parent: p} } // want wrapT:`^carries p0→r0, writes p0$`

// Writes only the fresh T.
func resetFresh(p *T) { // want resetFresh:`^writes p0$`
	q := wrapT(p)
	q.err = nil
}

// Silent: wrapT stores p in memory, which loses it, so resetFresh writes all
// of p. #68 does not narrow that.
func callerFresh() error {
	t := &T{err: mk()}
	log.Println(t.err)
	resetFresh(t)
	return t.err
}

// A copy of *p.
func clone(p *T) *T { // want clone:`^carries p0→r0$`
	c := *p
	return &c
}

func resetClone(p *T) {
	q := clone(p)
	q.err = nil
}

func callerClone() error {
	t := &T{err: mk()}
	log.Println(t.err) // want `error is logged here`
	resetClone(t)
	return t.err
}

// Stores an interface locally and reads it back, writes nothing.
func show(v any) string { // want show:`^carries p0→r0$`
	var s struct{ v any }
	s.v = v
	return fmt.Sprint(s.v)
}

func callerShow() error {
	t := &T{err: mk()}
	log.Println(t.err) // want `error is logged here`
	show(t)
	return t.err
}

// Ranges over a local slice of interfaces.
func showAll(a, b any) {
	for _, v := range []any{a, b} {
		fmt.Println(v)
	}
}

func callerShowAll() error {
	t := &T{err: mk()}
	log.Println(t.err) // want `error is logged here`
	showAll(t, 1)
	return t.err
}

// append to a copy: elements below len untouched.
func addErr(s []error, e error) []error { return append(s, e) } // want addErr:`^carries p0→r0, carries p1→r0$`

func callerAppend() error {
	errs := make([]error, 1, 4)
	errs[0] = mk()
	log.Println(errs[0]) // want `error is logged here`
	more := addErr(errs, mk())
	_ = more
	return errs[0]
}

func callerAppendLocal() error {
	errs := make([]error, 1, 4)
	errs[0] = mk()
	log.Println(errs[0]) // want `error is logged here`
	more := append(errs, mk())
	_ = more
	return errs[0]
}

type Holder struct{ errs []error }

func (h *Holder) Add(e error) { h.errs = append(h.errs, e) } // want Add:`^writes p0\.0$`

// Silent: Add assigns h.errs, which holds the logged element.
func callerHolder() error {
	h := &Holder{}
	err := mk()
	h.Add(err)
	log.Println(h.errs[0])
	h.Add(mk())
	return h.errs[0]
}

// A variable that holds one input, then another; writes only via q.
func reuse(p, q *T) { // want reuse:`^writes p1\.0$`
	x := p
	_ = x.err
	x = q
	x.err = nil
}

func callerReuse() error {
	a := &T{err: mk()}
	b := &T{}
	log.Println(a.err) // want `error is logged here`
	reuse(a, b)
	return a.err
}

// Getter returns a field pointer, not p.
func child(p *T) *T { return p.parent } // want child:`^carries p0\.1→r0$`

func resetChild(p *T) { child(p).err = nil } // want resetChild:`^writes p0\.1\.\*\.0$`

func callerChild() error {
	t := &T{err: mk(), parent: &T{}}
	log.Println(t.err) // want `error is logged here`
	resetChild(t)
	return t.err
}

// Call result a new object built from p by a constructor in a loop.
func newer(p *T) *T { // want newer:`^carries p0→r0, writes p0$`
	n := new(T)
	n.parent = p
	return n
}

func resetNewer(p *T) { newer(p).err = nil } // want resetNewer:`^writes p0$`

// Silent for the reason callerFresh is.
func callerNewer() error {
	t := &T{err: mk()}
	log.Println(t.err)
	resetNewer(t)
	return t.err
}
