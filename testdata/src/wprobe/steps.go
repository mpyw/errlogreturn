package wprobe

import "log"

type stepNode struct {
	next *stepNode
	err  error
}

// Many optional steps in a row. Each one doubles the ways back to the input, so
// the walk gives up and takes all of the input to be written.
func stepManyW(p *stepNode) { // want stepManyW:`^writes p0\.\*\*$`
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	if c() {
		p = p.next
	}
	p.err = nil
}

func stepManyCaller() error {
	n := &stepNode{}
	n.err = do()
	log.Println(n.err)
	stepManyW(n)
	return n.err
}

type stepBuilder struct{ err error }

func (b *stepBuilder) with() *stepBuilder { // want with:`^carries p0→r0$`
	if c() {
		return b
	}
	return b
}

// Many calls in a row that return their receiver at two places. They
// name it once, so the walk does not double.
func stepBuildW(t *stepBuilder) { // want stepBuildW:`^writes p0\.0$`
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t.err = nil
}

func stepBuildCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepBuildW(b)
	return b.err
}

// The same with no write keeps the report.
func stepReadOnly(t *stepBuilder) {
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
	t = t.with()
}

func stepReadOnlyCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err) // want `error is logged here`
	stepReadOnly(b)
	return b.err
}

// Many optional swaps in a row, past the limit of the walk.
func stepSwapW(p, q *stepBuilder) { // want stepSwapW:`^writes p0\.\*\*, writes p1\.\*\*$`
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	if c() {
		p, q = q, p
	}
	p.err = nil
}

func stepSwapCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepSwapW(&stepBuilder{}, b)
	return b.err
}

// The write is through a captured variable.
func stepCaptureW(p *stepBuilder) { // want stepCaptureW:`^writes p0\.\*\*$`
	func() {
		q := p
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		if c() {
			q = q.with()
		}
		q.err = nil
	}()
}

func stepCaptureCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepCaptureW(b)
	return b.err
}

// The write is below a pointer to a variable.
func stepCellW(pp **stepBuilder) { // want stepCellW:`^writes p0\.\*\*$`
	q := *pp
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	if c() {
		q = q.with()
	}
	q.err = nil
}

func stepCellCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	l := b
	stepCellW(&l)
	return b.err
}

type stepList []error

func (l *stepList) with() *stepList { // want with:`^carries p0→r0$`
	return l
}

// The write is to the variable itself.
func stepListW(l *stepList) { // want stepListW:`^writes p0\.\*\*$`
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	if c() {
		l = l.with()
	}
	*l = nil
}

func stepListCaller() stepList {
	l := stepList{do()}
	log.Println(l[0])
	stepListW(&l)
	return l
}

type stepHolder struct{ b *stepBuilder }

// The write is below a pointer that a struct holds.
func stepFieldW(h *stepHolder) { // want stepFieldW:`^writes p0\.\*\*$`
	q, r := h.b, h.b
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	q.err = nil
}

func stepFieldCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepFieldW(&stepHolder{b})
	return b.err
}

// One more function in between.
func stepFieldOuterW(h *stepHolder) { stepFieldW(h) } // want stepFieldOuterW:`^writes p0\.\*\*$`

func stepFieldOuterCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepFieldOuterW(&stepHolder{b})
	return b.err
}

// The write is below a pointer that a slice holds.
func stepElemW(s []*stepBuilder) { // want stepElemW:`^writes p0\.\*\*$`
	q, r := s[0], s[0]
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	q.err = nil
}

func stepElemCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepElemW([]*stepBuilder{b})
	return b.err
}

// The write is below a captured pointer to a variable.
func stepCellCaptureW(pp **stepBuilder) { // want stepCellCaptureW:`^writes p0\.\*\*$`
	func() {
		q, r := *pp, *pp
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		if c() {
			q, r = r, q
		}
		q.err = nil
	}()
}

func stepCellCaptureCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	l := b
	stepCellCaptureW(&l)
	return b.err
}

// Both the variable and what it points to are written, and one more function
// hands them on.
func stepBothW(pp **stepBuilder) { // want stepBothW:`^writes p0\.\*\*$`
	q, r := *pp, *pp
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	q.err = nil
	*pp = nil
}

func stepBothOuterW(pp **stepBuilder) { stepBothW(pp) } // want stepBothOuterW:`^writes p0\.\*\*$`

func stepBothCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	l := b
	stepBothOuterW(&l)
	return b.err
}

func (*stepNode) Error() string { return "" }

func stepDo() *stepNode { return &stepNode{} }

// A deferred closure writes past the limit and then clears the result.
func stepDeferClosure() (err *stepNode) {
	defer func() {
		q := err
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		if c() {
			q = q.next
		}
		q.err = nil
		err = nil
	}()
	err = stepDo()
	log.Println(err)
	return err
}

// A deferred call does the same.
func stepClearW(pp **stepNode) { // want stepClearW:`^writes p0\.\*\*$`
	q := *pp
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	if c() {
		q = q.next
	}
	q.err = nil
	*pp = nil
}

func stepDeferCall() (err *stepNode) {
	defer stepClearW(&err)
	err = stepDo()
	log.Println(err)
	return err
}

// The write is through an assertion.
func stepAssertW(x any) { // want stepAssertW:`^writes p0\.\*\*$`
	q, ok := x.(*stepBuilder)
	if !ok {
		return
	}
	r := &stepBuilder{}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	if c() {
		q, r = r, q
	}
	q.err = nil
}

func stepAssertCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepAssertW(b)
	return b.err
}

type stepWide struct{ a, b, c, d, e, f, g, h, i stepHolder }

// Writes past the limit at more places than a summary lists.
func stepWideW(w *stepWide) { // want stepWideW:`^writes p0\.\*\*$`
	stepFieldW(&w.a)
	stepFieldW(&w.b)
	stepFieldW(&w.c)
	stepFieldW(&w.d)
	stepFieldW(&w.e)
	stepFieldW(&w.f)
	stepFieldW(&w.g)
	stepFieldW(&w.h)
	stepFieldW(&w.i)
}

func stepWideCaller() error {
	b := &stepBuilder{}
	b.err = do()
	log.Println(b.err)
	stepWideW(&stepWide{i: stepHolder{b}})
	return b.err
}
