package syntax

import (
	"os"
	"path/filepath"
	"testing"
)

// FuzzParse checks that the parser never panics, and that every node of an
// accepted file has a valid, ordered position range.
func FuzzParse(f *testing.F) {
	files, _ := filepath.Glob("../examples/*.math")
	more, _ := filepath.Glob("testdata/*.math")
	for _, name := range append(files, more...) {
		if src, err := os.ReadFile(name); err == nil {
			f.Add(src)
		}
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		fset := NewFileSet()
		file, errs := ParseFile(fset, "fuzz.math", src)
		for _, e := range errs {
			if !e.Pos.IsValid() {
				t.Fatalf("error without position: %s", e.Msg)
			}
		}
		if len(errs) > 0 {
			return
		}
		Inspect(file, func(n Node) bool {
			if n.Pos() > n.End() {
				t.Fatalf("%T: position %d after end %d", n, n.Pos(), n.End())
			}
			return true
		})
	})
}
