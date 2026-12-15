// Package nilwraplib holds wrappers of package nilwrap from another package,
// so their facts are read across the package boundary.
package nilwraplib

import "fmt"

func WrapOut(err error) (out error) { // want WrapOut:`^carries p0→r0$`
	if err != nil {
		out = fmt.Errorf("w: %w", err)
	}
	return
}

func WrapG[T any](err error, v T) error { // want WrapG:`^carries p0→r0, carries p1→r0$`
	if err == nil {
		return nil
	}
	return fmt.Errorf("%v: %w", v, err)
}

func Deep(err error, n int) error { // want Deep:`^carries p0→r0$`
	if err == nil {
		return nil
	}
	if n == 0 {
		return err
	}
	return Deep(fmt.Errorf("w: %w", err), n-1)
}

type E struct{ Err error }

func (e *E) Error() string { return e.Err.Error() } // want Error:`^carries p0\.0→r0$`

func New(err error) error { // want New:`^carries p0→r0$`
	if err == nil {
		return nil
	}
	return &E{Err: err}
}
