package wprobe

import "log"

type stepNode struct {
	next *stepNode
	err  error
}

// Many optional steps in a row. Each one doubles the ways back to the input, so
// the walk gives up and takes all of the input to be written.
func stepManyW(p *stepNode) { // want stepManyW:`^writes p0$`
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
func stepSwapW(p, q *stepBuilder) { // want stepSwapW:`^writes p0, writes p1$`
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
func stepCaptureW(p *stepBuilder) { // want stepCaptureW:`^writes p0$`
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
func stepCellW(pp **stepBuilder) { // want stepCellW:`^writes p0\.\*$`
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
func stepListW(l *stepList) { // want stepListW:`^writes p0, writes p0\.\*$`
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
