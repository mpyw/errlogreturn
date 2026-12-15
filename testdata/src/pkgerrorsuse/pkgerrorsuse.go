package pkgerrorsuse

import (
	"log"

	"github.com/pkg/errors"
)

func mk() error { return errors.WithStack(nil) }

func logErr(err error, msg string) { log.Println(errors.Wrap(err, msg)) } // want logErr:`^logs p0, logs p1$`

func handler() error {
	err := mk()
	if err != nil {
		logErr(err, "handler") // want `error is logged by logErr`
		return err
	}
	return nil
}

func direct() error {
	err := mk()
	if err != nil {
		log.Println(errors.Wrap(err, "x")) // want `error is logged here`
		return err
	}
	return nil
}
