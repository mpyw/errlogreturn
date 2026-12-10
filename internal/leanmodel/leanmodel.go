//go:build leanmodel

package leanmodel

import (
	"bufio"
	"encoding/json"
	"os"
	"os/exec"
	"strings"
	"testing"
)

// Ask sends each request to the Lean model and returns its answers, in
// order. A request is a JSON object with "fn" naming the model's function.
func Ask(t *testing.T, requests []map[string]any) []json.RawMessage {
	t.Helper()
	bin := os.Getenv("ELR_LEAN_MODEL")
	if bin == "" {
		t.Fatal("ELR_LEAN_MODEL is not set: build it with `lake build` in proof/ and set it to proof/.lake/build/bin/elrmodel")
	}
	var in strings.Builder
	for _, r := range requests {
		line, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		in.Write(line)
		in.WriteByte('\n')
	}
	cmd := exec.Command(bin)
	cmd.Stdin = strings.NewReader(in.String())
	cmd.Stderr = os.Stderr
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("the Lean model failed: %v", err)
	}
	var answers []json.RawMessage
	sc := bufio.NewScanner(strings.NewReader(string(out)))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		line := json.RawMessage(append([]byte(nil), sc.Bytes()...))
		var failed struct {
			Error *string `json:"error"`
		}
		if json.Unmarshal(line, &failed) == nil && failed.Error != nil {
			t.Fatalf("the Lean model refused a request: %s", *failed.Error)
		}
		answers = append(answers, line)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("reading the Lean model's answers: %v", err)
	}
	if len(answers) != len(requests) {
		t.Fatalf("the Lean model answered %d of %d requests", len(answers), len(requests))
	}

	return answers
}
