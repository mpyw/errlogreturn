package main_test

import (
	"os/exec"
	"path/filepath"
	"testing"
)

// buildBinary builds the command as a user installs it.
//
//declscope:shared // e2e_test.go and sink_e2e_test.go run the built command
func buildBinary(t *testing.T) string {
	t.Helper()
	bin := filepath.Join(t.TempDir(), "errlogreturn")
	out, err := exec.Command("go", "build", "-o", bin, ".").CombinedOutput()
	if err != nil {
		t.Fatalf("go build: %v\n%s", err, out)
	}
	return bin
}
