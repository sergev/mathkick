package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

func runCmd(t *testing.T, stdin string, args ...string) (int, string, string) {
	t.Helper()
	var out, errOut bytes.Buffer
	code := run(args, strings.NewReader(stdin), &out, &errOut)
	return code, out.String(), errOut.String()
}

func TestCheck(t *testing.T) {
	if code, stdout, stderr := runCmd(t, "", "prove", "../../elab/testdata/decls.math"); code != 0 || stderr != "" || stdout != "double(n Nat) Nat\n" {
		t.Errorf("prove decls.math: exit %d\n%s%s", code, stdout, stderr)
	}
	code, _, stderr := runCmd(t, "", "prove", "-color=never", "../../examples/testdata/errors/lexical.math")
	if code != 1 || !strings.Contains(stderr, "lexical.math:4:10: error: letter U+6570 '数' not allowed in identifiers\n") {
		t.Errorf("prove lexical.math: exit %d\n%s", code, stderr)
	}
	code, _, stderr = runCmd(t, "", "prove", "-color=always", "../../examples/testdata/errors/lexical.math")
	if code != 1 || !strings.Contains(stderr, "\x1b[01;31merror:\x1b[m") {
		t.Errorf("prove -color=always: exit %d\n%q", code, stderr)
	}
	// Warnings do not fail.
	if code, _, stderr := runCmd(t, "", "prove", "../../examples/testdata/errors/lookalike.math"); code != 0 || !strings.Contains(stderr, "warning: identifier nаt mixes Cyrillic") {
		t.Errorf("prove lookalike.math: exit %d\n%s", code, stderr)
	}
	code, _, stderr = runCmd(t, "", "prove", "-cache=false", "-stats", "../../elab/testdata/decls.math")
	if code != 0 || !strings.Contains(stderr, "peak heap") || !strings.Contains(stderr, "slowest declarations:\n") || !strings.Contains(stderr, "decls.math:") {
		t.Errorf("prove -stats: exit %d\n%s", code, stderr)
	}
	// trace prints the proof state as notes, and the check succeeds.
	code, _, stderr = runCmd(t, "", "prove", "-cache=false", "-color=never", "testdata/trace.math")
	wantTrace := "testdata/trace.math:2:5: note: trace: 1 goal\n" +
		"    2 |     trace\n" +
		"      |     ^\n" +
		"testdata/trace.math:2:5: note: n Nat\n" +
		"testdata/trace.math:2:5: note: h 0 < n\n" +
		"testdata/trace.math:2:5: note: |- n != 0\n"
	if code != 0 || stderr != wantTrace {
		t.Errorf("prove trace.math: exit %d\n%s", code, stderr)
	}
	// Go's package clause is an error.
	if code, _, stderr := runCmd(t, "", "prove", "-cache=false", "-color=never", "testdata/clause.math"); code != 1 || strings.Count(stderr, "error:") != 1 || !strings.Contains(stderr, "clause.math:1:1: error: a file has no package clause") {
		t.Errorf("prove clause.math: exit %d\n%s", code, stderr)
	}
	// Unknown names get suggestions.
	_, _, stderr = runCmd(t, "", "prove", "-cache=false", "-color=never", "../../examples/testdata/errors/names.math")
	for _, want := range []string{"note: did you mean double?\n", "note: did you mean Nat.Succ?\n"} {
		if !strings.Contains(stderr, want) {
			t.Errorf("prove names.math: no %q in\n%s", want, stderr)
		}
	}
	// -v shows what auto, simp, and omega tried.
	verboseNotes := []string{
		"verbose.math:2:5: note: depth 5: |- a -> c: tried assumption, rfl, contradiction, intro\n",
		"verbose.math:2:5: note:   depth 4: |- c: tried assumption, rfl, contradiction, omega, apply f, simp\n",
		"verbose.math:6:5: note: h1: a ~> b\n",
		"verbose.math:6:5: note: … 4981 more rewrites …\n",
		"verbose.math:10:5: note: case right of x < y || y < x: y < x\n",
		"verbose.math:10:5: note: fact: -1*x + y + 1 >= 0\n",
	}
	for _, v := range []bool{false, true} {
		args := []string{"prove", "-cache=false", "-color=never", "testdata/verbose.math"}
		if v {
			args = append(args[:1], append([]string{"-v"}, args[1:]...)...)
		}
		code, _, stderr := runCmd(t, "", args...)
		if code != 1 {
			t.Errorf("prove -v=%v verbose.math: exit %d", v, code)
		}
		for _, n := range verboseNotes {
			if strings.Contains(stderr, n) != v {
				t.Errorf("prove -v=%v verbose.math: %q present: %v\n%s", v, n, !v, stderr)
			}
		}
	}
	if code, _, _ := runCmd(t, "", "prove", "-color=sometimes"); code != 2 {
		t.Errorf("bad flag: exit %d", code)
	}
	if code, _, _ := runCmd(t, "", "prove", "no/such/file.math"); code != 1 {
		t.Errorf("missing file: exit %d", code)
	}
}

func TestFmt(t *testing.T) {
	code, stdout, _ := runCmd(t, "func f( x Nat ) Nat {x+1}\n", "fmt")
	if code != 0 || stdout != "func f(x Nat) Nat { x + 1 }\n" {
		t.Errorf("fmt stdin: exit %d\n%s", code, stdout)
	}
	if code, _, stderr := runCmd(t, "func f( {", "fmt"); code != 1 || stderr == "" {
		t.Errorf("fmt syntax error: exit %d", code)
	}

	dir := t.TempDir()
	messy := filepath.Join(dir, "a.math")
	clean := filepath.Join(dir, "b.math")
	os.WriteFile(messy, []byte("func f( x Nat ) Nat {x+1}\nfunc g() Nat { 1 }\n"), 0o644)
	os.WriteFile(clean, []byte("func h() Nat { 1 }\n"), 0o644)

	if code, stdout, _ := runCmd(t, "", "fmt", "-l", dir); code != 0 || stdout != messy+"\n" {
		t.Errorf("fmt -l: exit %d\n%s", code, stdout)
	}
	code, stdout, _ = runCmd(t, "", "fmt", "-d", messy)
	want := "@@ -1,2 +1,2 @@\n-func f( x Nat ) Nat {x+1}\n+func f(x Nat) Nat { x + 1 }\n func g() Nat { 1 }\n"
	if code != 0 || !strings.HasSuffix(stdout, want) {
		t.Errorf("fmt -d: exit %d\n%s", code, stdout)
	}
	if code, _, _ := runCmd(t, "", "fmt", "-w", dir); code != 0 {
		t.Errorf("fmt -w: exit %d", code)
	}
	if src, _ := os.ReadFile(messy); string(src) != "func f(x Nat) Nat { x + 1 }\nfunc g() Nat { 1 }\n" {
		t.Errorf("fmt -w wrote:\n%s", src)
	}
	if code, stdout, _ := runCmd(t, "", "fmt", "-l", dir); code != 0 || stdout != "" {
		t.Errorf("fmt -l after -w: exit %d\n%s", code, stdout)
	}
	if code, _, _ := runCmd(t, "", "fmt", "-w"); code != 2 {
		t.Errorf("fmt -w on stdin: exit %d", code)
	}

	// A walk skips testdata below its root, but not a root named so.
	broken := filepath.Join(dir, "testdata", "broken.math")
	os.Mkdir(filepath.Dir(broken), 0o755)
	os.WriteFile(broken, []byte("func f( {"), 0o644)
	if code, stdout, stderr := runCmd(t, "", "fmt", "-l", dir); code != 0 || stdout != "" || stderr != "" {
		t.Errorf("fmt -l with testdata: exit %d\n%s%s", code, stdout, stderr)
	}
	if code, _, _ := runCmd(t, "", "fmt", "-l", filepath.Dir(broken)); code != 1 {
		t.Errorf("fmt -l testdata: exit %d", code)
	}
	if code, _, stderr := runCmd(t, "", "prove", dir+"/..."); code != 0 {
		t.Errorf("prove dir/... with testdata: exit %d\n%s", code, stderr)
	}
}

func TestUsage(t *testing.T) {
	if code, _, _ := runCmd(t, ""); code != 2 {
		t.Errorf("no command: exit %d", code)
	}
	if code, _, _ := runCmd(t, "", "frob"); code != 2 {
		t.Errorf("unknown command: exit %d", code)
	}
	if code, stdout, _ := runCmd(t, "", "help"); code != 0 || !strings.Contains(stdout, "usage:") {
		t.Errorf("help: exit %d", code)
	}
}

func TestLSP(t *testing.T) {
	msg := func(s string) string { return "Content-Length: " + strconv.Itoa(len(s)) + "\r\n\r\n" + s }
	in := msg(`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}`) +
		msg(`{"jsonrpc":"2.0","id":2,"method":"shutdown"}`) +
		msg(`{"jsonrpc":"2.0","method":"exit"}`)
	code, stdout, stderr := runCmd(t, in, "lsp")
	if code != 0 || stderr != "" || !strings.Contains(stdout, `"name":"mathkick"`) || !strings.Contains(stdout, `"id":2,"result":null`) {
		t.Errorf("lsp: exit %d\n%s\n%s", code, stdout, stderr)
	}
	if code, _, _ := runCmd(t, "", "lsp", "extra"); code != 2 {
		t.Errorf("lsp with an argument: exit %d, want 2", code)
	}
}
