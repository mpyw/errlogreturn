// Package wprobe holds the helpers of #68: each writes the memory of its caller
// through a shape that summaryWrites must list, so the caller that logs the
// error stored there, hands the memory over, and returns it is silent. A write
// through a call back into a function being summarized that hands it an
// interface, through a variable stored one input and then another, and through
// an interface stored in a local struct are still missed, and their callers are
// still reported.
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
func swapW(a, b any) { // want swapW:`^writes p0\.0$`
	if c() {
		swapW(b, a)
		return
	}
	a.(*T).err = nil
}

func swapCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	swapW(&u, &t)
	return t.err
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

// a pointer asserted with ok: the value is an Extract of the assertion's tuple.
func okW(a any) { // want okW:`^writes p0\.0$`
	if t, ok := a.(*T); ok {
		t.err = nil
	}
}

func okCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	okW(&t)
	return t.err
}

// a type switch is a chain of assertions with ok.
func switchW(a any) { // want switchW:`^writes p0\.0$`
	switch t := a.(type) {
	case *U:
		t.err = nil
	case *T:
		t.err = nil
	}
}

type U struct{ err error }

func switchCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	switchW(&t)
	return t.err
}

// an interface asserted to another interface, and that to a pointer.
func (t *T) mark() {}

type marker interface{ mark() }

func okIfaceW(a any) { // want okIfaceW:`^writes p0\.0$`
	if m, ok := a.(marker); ok {
		if t, ok := m.(*T); ok {
			t.err = nil
		}
	}
}

func okIfaceCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	okIfaceW(&t)
	return t.err
}

// asserted out of a merge, and handed on to a function that writes.
func okPhiW(a, b any) { // want okPhiW:`^writes p0\.0, writes p1\.0$`
	x := a
	if c() {
		x = b
	}
	if t, ok := x.(*T); ok {
		directW(t)
	}
}

func okPhiCaller() error {
	var t, u T
	t.err = do()
	log.Println(t.err)
	okPhiW(&u, &t)
	return t.err
}

// a closure writes through the pointer. The capture stores it in a variable,
// which loses it, as it does without ok.
func okCaptureW(a any) { // want okCaptureW:`^writes p0$`
	if t, ok := a.(*T); ok {
		func() { t.err = nil }()
	}
}

func okCaptureCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	okCaptureW(&t)
	return t.err
}

// control: a write to a field the caller does not read.
func okNextW(a any) { // want okNextW:`^writes p0\.1$`
	if t, ok := a.(*T); ok {
		t.next = nil
	}
}

func okNextCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	okNextW(&t)
	return t.err
}

// control: a struct asserted out of an interface is a copy.
func okCopyW(a any) {
	if t, ok := a.(T); ok {
		t.err = nil
		log.Println(t.next)
	}
}

func okCopyCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	okCopyW(t)
	return t.err
}

// control: an interface that holds a *T holds no *U, so these are two errors.
// store.Locate stops at an assertion with ok to tell them apart.
func okTwoTypes(a any) error { // want okTwoTypes:`^carries nothing$`
	if t, ok := a.(*T); ok {
		log.Println(t.err)
	}
	if u, ok := a.(*U); ok {
		return u.err
	}
	return nil
}

// A write through a pointer loaded from memory may reach each variable whose
// address is stored. So this misses a true report, as it does when okStepW
// asserts without ok or takes a *T.
func okStepW(a any) { // want okStepW:`^writes p0\.1\.\*\.1$`
	if t, ok := a.(*T); ok {
		t.next.next = nil
	}
}

func okStepStoredCaller(q *struct{ cur *T }, root *T) error { // want okStepStoredCaller:`^writes p0\.0, writes p1\.1\.\*\.1$`
	t := &T{}
	q.cur = t
	t.err = do()
	log.Println(t.err)
	okStepW(root)
	return t.err
}

// control: the same with no address stored.
func okStepOwnCaller(root *T) error { // want okStepOwnCaller:`^writes p0\.0, writes p0\.1\.\*\.1$`
	root.err = do()
	log.Println(root.err) // want `error is logged here`
	okStepW(root)
	return root.err
}

// control: a slice, a map or a channel that is asserted with ok and lost, as
// printing it does, is written at its elements. A caller that hands over a
// pointer to a struct is still reported.
func okPrintW(a any) { // want okPrintW:`^writes p0\.\[\]$`
	switch x := a.(type) {
	case []error:
		log.Println(x)
	case map[string]error:
		log.Println(x)
	case chan error:
		log.Println(x)
	case *T:
		log.Println(x.next == nil)
	}
}

func okPrintCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	okPrintW(&t)
	return t.err
}

// control: the same where the slice is cut and merged, or handed to an
// interface method.
func okMergeW(a any, w interface{ Write([]byte) (int, error) }) { // want okMergeW:`^writes p0\.\[\]$`
	var out []error
	switch x := a.(type) {
	case []error:
		out = x[:1]
	case []byte:
		_, _ = w.Write(x)
	}
	log.Println(out)
}

func okMergeCaller() error {
	var t T
	t.err = do()
	log.Println(t.err) // want `error is logged here`
	okMergeW(&t, nil)
	return t.err
}

// a closure writes an element of the slice it captures.
func okElemCaptureW(a any) { // want okElemCaptureW:`^writes p0\.\[\]$`
	if x, ok := a.([]error); ok {
		func() { x[0] = nil }()
	}
}

func okElemCaptureCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	okElemCaptureW(errs)
	return errs[0]
}

// writes to an element, to a map entry, and to every element.
func okElemW(a any) { // want okElemW:`^writes p0\.\[0\]$`
	if x, ok := a.([]error); ok {
		x[0] = nil
	}
}

func okElemCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	okElemW(errs)
	return errs[0]
}

func okMapW(a any, k string) { // want okMapW:`^writes p0\.\[\]$`
	if m, ok := a.(map[string]error); ok {
		m[k] = nil
	}
}

func okMapCaller() error {
	m := map[string]error{"x": do()}
	log.Println(m["x"])
	okMapW(m, "x")
	return m["x"]
}

func okClearW(a any) { // want okClearW:`^writes p0\.\[\]$`
	if x, ok := a.([]error); ok {
		clear(x)
	}
}

func okClearCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	okClearW(errs)
	return errs[0]
}

// a slice handed to a function value, which may write it.
func okFuncW(a any, f func([]error)) { // want okFuncW:`^writes p0\.\[\]$`
	if x, ok := a.([]error); ok {
		f(x)
	}
}

func okFuncCaller(f func([]error)) error {
	errs := []error{do()}
	log.Println(errs[0])
	okFuncW(errs, f)
	return errs[0]
}

// a value of a named pointer type is a pointer, so all below it is lost.
type ptrT *T

func okNamedW(a any) { // want okNamedW:`^writes p0$`
	if x, ok := a.(ptrT); ok {
		func() { x.err = nil }()
	}
}

func okNamedCaller() error {
	var t T
	t.err = do()
	log.Println(t.err)
	okNamedW(ptrT(&t))
	return t.err
}
