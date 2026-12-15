package resultlogslib

import "fmt"

// Wrap returns nil for nil, as most wrappers do.
func Wrap(err error) error { // want Wrap:`^carries p0→r0$`
	if err == nil {
		return nil
	}
	return fmt.Errorf("w: %w", err)
}

func WrapAlways(err error) error { return fmt.Errorf("w: %w", err) } // want WrapAlways:`^carries p0→r0$`

type Wrapper interface{ Wrap(error) error }

// Pick returns a on some runs and b on others.
func Pick(a, b error, first bool) error { // want Pick:`^sometimes carries p0→r0, sometimes carries p1→r0$`
	if first {
		return a
	}
	return b
}
