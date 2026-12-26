package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestLongProofError: an error at the end of a long proof is reported at
// once. The time to find that the proof is incomplete was exponential in
// its length, and -timeout did not stop it.
func TestLongProofError(t *testing.T) {
	src := "theorem T(x Nat) x == x {\n" +
		strings.Repeat("    var h x == x = proof { rfl }\n", 60) +
		"    exact Foo(_)\n}\n"
	file := filepath.Join(t.TempDir(), "long.math")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	code, _, stderr := runCmd(t, "", "prove", "-cache=false", "-color=never", "-timeout=20s", file)
	if code != 1 || !strings.Contains(stderr, "undefined: Foo") || strings.Contains(stderr, "time limit") {
		t.Errorf("exit %d\n%s", code, stderr)
	}
}
