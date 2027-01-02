package main_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestVetMethodOfIndirectImport runs the command through go vet, which hands
// each package the facts of its direct imports alone. The methods that app
// calls log their argument, and are declared in a package that only its import
// imports, so their facts must be passed on.
func TestVetMethodOfIndirectImport(t *testing.T) {
	bin := buildBinary(t)
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example.com/e2e\n\ngo 1.27\n",
		"logs/logs.go": `package logs

import "log/slog"

type Logger struct{}

func (*Logger) Fail(err error) { slog.Error("failed", "err", err) }

type Typed[T any] struct{}

func (Typed[T]) Fail(err error) { slog.Error("failed", "err", err) }
`,
		"with/with.go": `package with

import "example.com/e2e/logs"

func Logger() *logs.Logger     { return &logs.Logger{} }
func Typed() logs.Typed[int]   { return logs.Typed[int]{} }
func Fail(err error)           { Logger().Fail(err) }
`,
		"app/app.go": `package app

import (
	"errors"

	"example.com/e2e/with"
)

func do() error { return errors.New("x") }

func Method() error  { err := do(); with.Logger().Fail(err); return err }
func Generic() error { err := do(); with.Typed().Fail(err); return err }
func Func() error    { err := do(); with.Fail(err); return err }
`,
	}
	for name, src := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "vet", "-vettool="+bin, "./...")
	cmd.Dir = dir
	// go vet fails when it reports.
	out, _ := cmd.CombinedOutput()
	for _, want := range []string{
		"app.go:11:37: error is logged by (*Logger).Fail",
		"app.go:12:37: error is logged by (Typed).Fail",
		"app.go:13:37: error is logged by Fail",
	} {
		if !strings.Contains(string(out), want) {
			t.Errorf("no %q in the output:\n%s", want, out)
		}
	}
}
