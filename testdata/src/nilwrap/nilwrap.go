// Package nilwrap holds the wrappers a review of #62 found: each returns nil
// for nil, by a nil test, a nil named result, errors.Is(err, nil) or a filter,
// and wraps the error otherwise. A nil return neither carries the input nor
// leaves it out, so each wrapper carries it, a helper that logs its result logs
// the input, and a caller that hands the helper an error and returns it is
// reported.
package nilwrap

import (
	"errors"
	"fmt"
	"io"
	"log"

	"nilwraplib"
)

func mk() error { return errors.New("x") }
func c() bool   { return len(log.Prefix()) > 0 }

// A: named result set only when err != nil, one return.
func wrapOut(err error) (out error) { // want wrapOut:`^carries p0→r0$`
	if err != nil {
		out = fmt.Errorf("w: %w", err)
	}
	return
}
func logA(err error) { log.Println(wrapOut(err)) } // want logA:`^logs p0$`
func callerA() error {
	err := mk()
	if err != nil {
		logA(err) // want "error is logged by logA"
		return err
	}
	return nil
}

// B: var out; if err != nil {out = ...}; return out
func wrapVar(err error) error { // want wrapVar:`^carries p0→r0$`
	var out error
	if err != nil {
		out = fmt.Errorf("w: %w", err)
	}
	return out
}
func logB(err error) { log.Println(wrapVar(err)) } // want logB:`^logs p0$`
func callerB() error {
	err := mk()
	logB(err) // want "error is logged by logB"
	return err
}

// C: guard written as err != nil branch.
func wrapNe(err error) error { // want wrapNe:`^carries p0→r0$`
	if err != nil {
		return fmt.Errorf("w: %w", err)
	}
	return nil
}
func logC(err error) { log.Println(wrapNe(err)) } // want logC:`^logs p0$`
func callerC() error {
	err := mk()
	logC(err) // want "error is logged by logC"
	return err
}

// D: nil != err.
func wrapNe2(err error) error { // want wrapNe2:`^carries p0→r0$`
	if nil != err {
		return fmt.Errorf("w: %w", err)
	}
	return nil
}
func logD(err error) { log.Println(wrapNe2(err)) } // want logD:`^logs p0$`
func callerD() error {
	err := mk()
	logD(err) // want "error is logged by logD"
	return err
}

// E: filter by errors.Is (returns nil on a non-nil path).
func wrapEOF(err error) error { // want wrapEOF:`^carries p0→r0$`
	if errors.Is(err, io.EOF) {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}
func logE(err error) { log.Println(wrapEOF(err)) } // want logE:`^logs p0$`
func callerE() error {
	err := mk()
	logE(err) // want "error is logged by logE"
	return err
}

// F: nil guard via errors.Is(err, nil).
func wrapIsNil(err error) error { // want wrapIsNil:`^carries p0→r0$`
	if errors.Is(err, nil) {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}
func logF(err error) { log.Println(wrapIsNil(err)) } // want logF:`^logs p0$`
func callerF() error {
	err := mk()
	logF(err) // want "error is logged by logF"
	return err
}

// G: type switch returning the asserted value.
type ME struct{ msg string }

func (m *ME) Error() string { return m.msg } // want Error:`^carries p0\.0→r0$`

func wrapTS(err error) error { // want wrapTS:`^carries p0→r0$`
	switch e := err.(type) {
	case *ME:
		return e
	default:
		return fmt.Errorf("w: %w", err)
	}
}
func logG(err error) { log.Println(wrapTS(err)) } // want logG:`^logs p0$`
func callerG() error {
	err := mk()
	logG(err) // want "error is logged by logG"
	return err
}

// H: errors.As returning the target. e is an error in err's chain, which
// carries err as errors.Unwrap's result does, so wrapAs carries err on every
// return.
func wrapAs(err error) error { // want wrapAs:`^carries p0→r0$`
	var e *ME
	if errors.As(err, &e) {
		return e
	}
	return fmt.Errorf("w: %w", err)
}
func logH(err error) { log.Println(wrapAs(err)) } // want logH:`^logs p0$`
func callerH() error {
	err := mk()
	logH(err) // want "error is logged by logH"
	return err
}

// The same target, logged inline.
func callerHInline() error {
	err := mk()
	var e *ME
	if errors.As(err, &e) {
		log.Println(e) // want "error is logged here"
	}
	return err
}

// I: loop wrapper.
func wrapLoop(err error, n int) error { // want wrapLoop:`^carries p0→r0$`
	for i := 0; i < n; i++ {
		err = fmt.Errorf("w%d: %w", i, err)
	}
	return err
}
func logI(err error) { log.Println(wrapLoop(err, 3)) } // want logI:`^logs p0$`
func callerI() error {
	err := mk()
	logI(err) // want "error is logged by logI"
	return err
}

// J: generic, same package.
func wrapG[T any](err error, v T) error { // want wrapG:`^carries p0→r0, carries p1→r0$`
	if err == nil {
		return nil
	}
	return fmt.Errorf("%v: %w", v, err)
}
func logJ(err error) { log.Println(wrapG(err, 1)) } // want logJ:`^logs p0$`
func callerJ() error {
	err := mk()
	logJ(err) // want "error is logged by logJ"
	return err
}

// K: generic, other package.
func logK(err error) { log.Println(nilwraplib.WrapG(err, "k")) } // want logK:`^logs p0$`
func callerK() error {
	err := mk()
	logK(err) // want "error is logged by logK"
	return err
}

// L: named-result wrapper, other package.
func logL(err error) { log.Println(nilwraplib.WrapOut(err)) } // want logL:`^logs p0$`
func callerL() error {
	err := mk()
	logL(err) // want "error is logged by logL"
	return err
}

// M: recursive nil-guarded wrapper, other package.
func logM(err error) { log.Println(nilwraplib.Deep(err, 2)) } // want logM:`^logs p0$`
func callerM() error {
	err := mk()
	logM(err) // want "error is logged by logM"
	return err
}

// N: custom struct constructor, other package.
func logN(err error) { log.Println(nilwraplib.New(err)) } // want logN:`^logs p0$`
func callerN() error {
	err := mk()
	logN(err) // want "error is logged by logN"
	return err
}

// O: two results.
func wrap2(err error) (error, bool) { // want wrap2:`^carries p0→r0$`
	if err == nil {
		return nil, false
	}
	return fmt.Errorf("w: %w", err), true
}
func logO(err error) { // want logO:`^logs p0$`
	e, _ := wrap2(err)
	log.Println(e)
}
func callerO() error {
	err := mk()
	logO(err) // want "error is logged by logO"
	return err
}

// P: closure wrapper.
func logP(err error) { // want logP:`^logs p0$`
	w := func(e error) error {
		if e == nil {
			return nil
		}
		return fmt.Errorf("w: %w", e)
	}
	log.Println(w(err))
}
func callerP() error {
	err := mk()
	logP(err) // want "error is logged by logP"
	return err
}

// Q: nil-guard combined with ||.
func wrapOr(err error, quiet bool) error { // want wrapOr:`^carries p0→r0$`
	if err == nil || quiet {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}
func logQ(err error) { log.Println(wrapOr(err, false)) } // want logQ:`^logs p0$`
func callerQ() error {
	err := mk()
	logQ(err) // want "error is logged by logQ"
	return err
}

// R: wrap only if not already wrapped (returns input or wrapped).
func ensure(err error) error { // want ensure:`^carries p0→r0$`
	var me *ME
	if errors.As(err, &me) {
		return err
	}
	return fmt.Errorf("w: %w", err)
}
func logR(err error) { log.Println(ensure(err)) } // want logR:`^logs p0$`
func callerR() error {
	err := mk()
	logR(err) // want "error is logged by logR"
	return err
}

// S: wrapper with nil guard after a log-free normalization through a param copy.
func wrapCopy(err error) error { // want wrapCopy:`^carries p0→r0$`
	e := err
	if e == nil {
		return nil
	}
	return fmt.Errorf("w: %w", e)
}
func logS(err error) { log.Println(wrapCopy(err)) } // want logS:`^logs p0$`
func callerS() error {
	err := mk()
	logS(err) // want "error is logged by logS"
	return err
}

// T: mutual recursion.
func even(err error, n int) error { // want even:`^carries p0→r0$`
	if n == 0 {
		return err
	}
	return odd(fmt.Errorf("e: %w", err), n-1)
}
func odd(err error, n int) error { // want odd:`^carries p0→r0$`
	if n == 0 {
		return err
	}
	return even(fmt.Errorf("o: %w", err), n-1)
}
func logT(err error) { log.Println(even(err, 3)) } // want logT:`^logs p0$`
func callerT() error {
	err := mk()
	logT(err) // want "error is logged by logT"
	return err
}

// U: wrapper calling another wrapper with a nil guard through it.
func wrapU(err error) error { // want wrapU:`^carries p0→r0$`
	if err == nil {
		return nil
	}
	return wrapOut(err)
}
func logU(err error) { log.Println(wrapU(err)) } // want logU:`^logs p0$`
func callerU() error {
	err := mk()
	logU(err) // want "error is logged by logU"
	return err
}

// V: direct log of named-result wrapper (not through a helper).
func callerV() error {
	err := mk()
	if err != nil {
		log.Println(wrapOut(err)) // want "error is logged here"
		return err
	}
	return nil
}

// W: direct log of nil-guard wrapper result.
func callerW() error {
	err := mk()
	log.Println(wrapNe(err)) // want "error is logged here"
	return err
}

var _ = c
