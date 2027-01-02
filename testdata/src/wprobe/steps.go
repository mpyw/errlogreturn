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

// Many calls in a row that return their receiver at two places.
func stepBuildW(t *stepBuilder) { // want stepBuildW:`^writes p0$`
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
