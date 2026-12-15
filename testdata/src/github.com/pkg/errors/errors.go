package errors

type withMessage struct {
	cause error
	msg   string
}

func (w *withMessage) Error() string { return w.msg + ": " + w.cause.Error() }
func (w *withMessage) Unwrap() error { return w.cause }

type withStack struct {
	error
	pcs []uintptr
}

func (w *withStack) Unwrap() error { return w.error }

func Wrap(err error, message string) error {
	if err == nil {
		return nil
	}
	err = &withMessage{cause: err, msg: message}
	return &withStack{err, nil}
}

func WithStack(err error) error {
	if err == nil {
		return nil
	}
	return &withStack{err, nil}
}
