package wprobe

import "log"

// Many optional appends in a row, as in a method that encodes the fields that
// are set. Each one doubles the paths through the function, so a walk of every
// path does not end, and this test times out.
func appManyW(s []error) { // want appManyW:`^writes p0\.\[\]$`
	out := s[:0]
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
	if c() {
		out = append(out, nil)
	}
}

func appManyCaller() error {
	errs := []error{do()}
	log.Println(errs[0])
	appManyW(errs)
	return errs[0]
}
