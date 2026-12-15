package resultlogs

import (
	"errors"
	"fmt"
	"log"

	"resultlogslib"
)

func mk() error { return errors.New("x") }

func wrap(err error) error { // want wrap:`^carries p0→r0$`
	if err == nil {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}

// nil-guarded wrapper, same package.
func logWrapped(err error) { log.Println(wrap(err)) } // want logWrapped:`^logs p0$`

func callerNilGuard() error {
	err := mk()
	if err != nil {
		logWrapped(err) // want `error is logged by logWrapped`
		return err
	}
	return nil
}

// nil-guarded wrapper, other package.
func logWrappedLib(err error) { log.Println(resultlogslib.Wrap(err)) } // want logWrappedLib:`^logs p0$`

func callerNilGuardLib() error {
	err := mk()
	if err != nil {
		logWrappedLib(err) // want `error is logged by logWrappedLib`
		return err
	}
	return nil
}

func logWrappedAlways(err error) { log.Println(resultlogslib.WrapAlways(err)) } // want logWrappedAlways:`^logs p0$`

func callerAlways() error {
	err := mk()
	logWrappedAlways(err) // want `error is logged by logWrappedAlways`
	return err
}

// Interface method wrapper.
func logVia(w resultlogslib.Wrapper, err error) { log.Println(w.Wrap(err)) } // want logVia:`^logs p1, writes p1$`

func callerIface(w resultlogslib.Wrapper) error {
	err := mk()
	logVia(w, err) // want `error is logged by logVia`
	return err
}

// Function value wrapper.
func logFn(f func(error) error, err error) { log.Println(f(err)) } // want logFn:`^logs p1, writes p1$`

func callerFn() error {
	err := mk()
	logFn(resultlogslib.WrapAlways, err) // want `error is logged by logFn`
	return err
}

// Wrapper that panics on one path.
func mustWrap(err error) error { // want mustWrap:`^carries p0→r0$`
	if err == nil {
		panic("nil")
	}
	return fmt.Errorf("w: %w", err)
}

func logMust(err error) { log.Println(mustWrap(err)) } // want logMust:`^logs p0$`

func callerMust() error {
	err := mk()
	logMust(err) // want `error is logged by logMust`
	return err
}

// Named result set in a defer. The trace does not follow the write in the
// deferred call, so deferWrap is read as carrying nothing and the caller is
// not reported.
func deferWrap(err error) (out error) { // want deferWrap:`^carries nothing$`
	defer func() { out = fmt.Errorf("d: %w", err) }()
	return nil
}

func logDefer(err error) { log.Println(deferWrap(err)) }

func callerDefer() error {
	err := mk()
	logDefer(err)
	return err
}

// Wrap on some paths, return as is on others.
func maybeWrap(err error, b bool) error { // want maybeWrap:`^carries p0→r0$`
	if b {
		return fmt.Errorf("w: %w", err)
	}
	return err
}

func logMaybe(err error, b bool) { log.Println(maybeWrap(err, b)) } // want logMaybe:`^logs p0$`

func callerMaybe(b bool) error {
	err := mk()
	logMaybe(err, b) // want `error is logged by logMaybe`
	return err
}

// Recursive wrapper.
func deepWrap(err error, n int) error { // want deepWrap:`^carries p0→r0$`
	if n == 0 {
		return err
	}
	return deepWrap(fmt.Errorf("w: %w", err), n-1)
}

func logDeep(err error) { log.Println(deepWrap(err, 3)) } // want logDeep:`^logs p0$`

func callerDeep() error {
	err := mk()
	logDeep(err) // want `error is logged by logDeep`
	return err
}

// Method on a type with a body.
type W struct{}

func (W) Wrap(err error) error { // want Wrap:`^carries p1→r0$`
	if err == nil {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}

func logMethod(err error) { log.Println(W{}.Wrap(err)) } // want logMethod:`^logs p0$`

func callerMethod() error {
	err := mk()
	if err != nil {
		logMethod(err) // want `error is logged by logMethod`
		return err
	}
	return nil
}

// errors.Join
func logJoin(a, b error) { log.Println(errors.Join(a, b)) } // want logJoin:`^logs p0, logs p1$`

func callerJoin() error {
	err := mk()
	logJoin(err, nil) // want `error is logged by logJoin`
	return err
}

// ===== SHOULD NOT REPORT =====

// pick returns a on some runs and b on others.
func pick(a, b error) error { // want pick:`^sometimes carries p0→r0, sometimes carries p1→r0$`
	if mk() != nil {
		return a
	}
	return b
}

// The helper logs a or b, whichever pick returns. It logs b only on the runs
// where pick returns b, so it does not log either on every run (#62).
func logPick(a, b error) {
	log.Println(pick(a, b))
}

func callerPick() error {
	err := mk()
	other := mk()
	logPick(err, other)
	return other
}

// The same through a function in another package, which a fact describes.
func logPickLib(a, b error, first bool) {
	log.Println(resultlogslib.Pick(a, b, first))
}

func callerPickLib() error {
	err := mk()
	other := mk()
	logPickLib(err, other, true)
	return other
}

// keepDeep returns a on every return, alone or joined with b, and b on some.
func keepDeep(a, b error, n int) error { // want keepDeep:`^carries p0→r0, sometimes carries p1→r0$`
	if n == 0 {
		return a
	}
	if n == 1 {
		return errors.Join(a, b)
	}
	return keepDeep(a, b, n-1)
}

// The helper logs a on every run, and b only on some.
func logKeepDeep(a, b error) { // want logKeepDeep:`^logs p0$`
	log.Println(keepDeep(a, b, 3))
}

func callerKeepDeep() error {
	err := mk()
	other := mk()
	logKeepDeep(other, err)
	return err
}

func callerKeepDeepFirst() error {
	err := mk()
	other := mk()
	logKeepDeep(err, other) // want `error is logged by logKeepDeep`
	return err
}
