package elab

import (
	"errors"
	"testing"

	"mathkick/syntax"
)

// TestInstantiateInterrupt: instantiate stops at the interrupt while the
// package is checked, and not after, when Info prints types.
func TestInstantiateInterrupt(t *testing.T) {
	e := metaElab(t)
	A := e.newMeta(tType, syntax.NoPos, "A", "")
	e.assign(e.metaOf(A), tNat)
	conf := *e.c.conf
	conf.Interrupt = func() error { return errors.New("stop") }
	e.c.conf = &conf
	stops := func() (stopped bool) {
		defer func() {
			if r := recover(); r != nil {
				if _, ok := r.(interrupted); !ok {
					panic(r)
				}
				stopped = true
			}
		}()
		for range 1000 {
			e.instantiate(A)
		}
		return false
	}
	if !stops() {
		t.Error("instantiate does not poll the interrupt")
	}
	e.c.done = true
	if stops() {
		t.Error("instantiate stopped after the check")
	}
}
