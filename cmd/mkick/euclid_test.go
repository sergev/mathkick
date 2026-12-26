package main

import (
	"io"
	"testing"

	"mathkick/diag"
	"mathkick/elab"
	"mathkick/kernel"
	"mathkick/syntax"
)

const (
	systemE     = "euclid/systeme"
	euclidModel = "euclid/model"
	tarski      = "euclid/tarski"
	tarskiPlane = "euclid/tarski/plane"
)

// interpretation replaces the constants of euclid/systeme by those of the
// same name in euclid/model, over a field k with the instance inst.
type interpretation struct {
	t       *testing.T
	env     *kernel.Env
	k, inst *kernel.Expr
	memo    map[*kernel.Expr]*kernel.Expr
}

// constant returns what the model has for the constant n of System E:
// the declaration of its name, applied to the field, or, for a definition
// or a theorem that the model lacks, its value, interpreted.
func (in *interpretation) constant(n kernel.Name) *kernel.Expr {
	m, ok := in.env.Lookup(kernel.MkName(euclidModel, n.Parts()...))
	if !ok {
		d, _ := in.env.Lookup(n)
		if d.Value() == nil {
			in.t.Fatalf("%s has no interpretation in the model", n)
		}
		return in.expr(d.Value())
	}
	if len(m.LevelParams()) != 0 {
		in.t.Fatalf("%s has level parameters", m.Name())
	}
	c := kernel.App(kernel.Const(m.Name()), in.k)
	// All but Point and Real also take the instance.
	if ty := m.Type().Body(); ty.Kind() == kernel.KPi {
		if f, _ := kernel.AppArgs(ty.Type()); f.Kind() == kernel.KConst && f.ConstName() == kernel.MkName(euclidModel, "EuclideanField") {
			c = kernel.App(c, in.inst)
		}
	}
	return c
}

func (in *interpretation) expr(e *kernel.Expr) *kernel.Expr {
	if r, ok := in.memo[e]; ok {
		return r
	}
	r := e
	switch e.Kind() {
	case kernel.KConst:
		if e.ConstName().Pkg() == systemE {
			r = in.constant(e.ConstName())
		}
	case kernel.KApp:
		r = kernel.App(in.expr(e.Fn()), in.expr(e.Arg()))
	case kernel.KLam:
		r = kernel.Lam(e.Name(), e.Info(), in.expr(e.Type()), in.expr(e.Body()))
	case kernel.KPi:
		r = kernel.Pi(e.Name(), e.Info(), in.expr(e.Type()), in.expr(e.Body()))
	case kernel.KLet:
		r = kernel.Let(e.Name(), in.expr(e.Type()), in.expr(e.Value()), in.expr(e.Body()))
	case kernel.KProj:
		r = kernel.Proj(e.ConstName(), e.Index(), in.expr(e.Arg()))
	}
	in.memo[e] = r
	return r
}

// euclidRecords checks the module euclid, and returns its records with the
// environment they build.
func euclidRecords(t *testing.T) (*kernel.Env, []kernel.Record) {
	t.Helper()
	fset := syntax.NewFileSet()
	list := diag.NewList(fset)
	var recs []kernel.Record
	if err := checkPaths(fset, []string{"../../examples/euclid/..."}, checkOptions{records: &recs}, io.Discard, list); err != nil {
		t.Fatal(err)
	}
	if n := list.ErrorCount(); n > 0 {
		t.Fatalf("%d errors", n)
	}
	env := kernel.NewEnv()
	for _, r := range recs {
		if err := env.Replay(r); err != nil {
			t.Fatal(err)
		}
	}
	return env, recs
}

// TestEuclidModel checks that euclid/model is a model of the axioms of
// euclid/systeme: for each axiom, it has a declaration of the same name,
// whose type is the axiom's, interpreted in the model, and which depends
// on no axiom. Then the proofs of euclid/book1, interpreted, prove their
// theorems about the model. The kernel decides all of it.
func TestEuclidModel(t *testing.T) {
	env, recs := euclidRecords(t)
	k := kernel.NewLocal("K", kernel.BImplicit, kernel.Sort(kernel.LSucc(kernel.LZero())))
	inst := kernel.NewLocal("inst", kernel.BInstImplicit, kernel.App(kernel.Const(kernel.MkName(euclidModel, "EuclideanField")), k))
	in := &interpretation{t: t, env: env, k: k, inst: inst, memo: map[*kernel.Expr]*kernel.Expr{}}
	tc := env.NewTypeChecker(nil)
	// proves reports whether the term e has the type ty.
	proves := func(name kernel.Name, e, ty *kernel.Expr) {
		t.Helper()
		got, err := tc.Infer(e)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			return
		}
		if ok, err := tc.IsDefEq(got, ty); err != nil || !ok {
			t.Errorf("%s: the model has\n%s\nwant\n%s\n(%v)", name, got, ty, err)
		}
	}
	axioms, theorems := 0, 0
	for _, r := range recs {
		switch r.Name.Pkg() {
		case systemE:
			m := kernel.MkName(euclidModel, r.Name.Parts()...)
			if _, ok := env.Lookup(m); !ok && r.Kind != kernel.RecAxiom {
				continue // derived from the axioms, and so interpreted
			}
			c := in.constant(r.Name)
			proves(r.Name, c, in.expr(r.Type))
			if r.Kind == kernel.RecDefinition {
				if ok, err := tc.IsDefEq(c, in.expr(r.Value)); err != nil || !ok {
					t.Errorf("%s: the model has another definition (%v)", r.Name, err)
				}
			}
			if as := elab.Axioms(env, m); len(as) > 0 {
				t.Errorf("%s depends on axioms: %v", m, as)
			}
			if r.Kind == kernel.RecAxiom {
				axioms++
			}
		case "euclid/book1":
			if r.Kind == kernel.RecTheorem {
				proves(r.Name, in.expr(r.Value), in.expr(r.Type))
				theorems++
			}
		}
	}
	if axioms == 0 || theorems == 0 {
		t.Errorf("checked %d axioms and %d theorems", axioms, theorems)
	}
	t.Logf("%d axioms hold in the model, and %d theorems", axioms, theorems)
}

// TestTarski checks that euclid/tarski and its model, euclid/tarski/plane,
// declare no axioms and depend on none, and that the model has an instance
// of each interface.
func TestTarski(t *testing.T) {
	env, recs := euclidRecords(t)
	theorems := map[string]int{}
	for _, r := range recs {
		pkg := r.Name.Pkg()
		if pkg != tarski && pkg != tarskiPlane {
			continue
		}
		switch r.Kind {
		case kernel.RecAxiom:
			t.Errorf("%s is an axiom", r.Name)
		case kernel.RecTheorem, kernel.RecDefinition:
			if as := elab.Axioms(env, r.Name); len(as) > 0 {
				t.Errorf("%s depends on axioms: %v", r.Name, as)
			}
			if r.Kind == kernel.RecTheorem {
				theorems[pkg]++
			}
		}
	}
	if theorems[tarski] == 0 || theorems[tarskiPlane] == 0 {
		t.Errorf("checked theorems: %v", theorems)
	}
	for _, class := range []string{"Tarski", "TarskiPlane", "TarskiEuclidean", "CircleContinuity"} {
		if _, ok := env.Lookup(kernel.MkName(tarskiPlane, "Plane"+class)); !ok {
			t.Errorf("the plane has no instance of %s", class)
		}
	}
}
