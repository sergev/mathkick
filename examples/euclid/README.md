# Euclid's Elements in System E

These packages port propositions of Euclid's *Elements* from the Lean proofs of Elements-of-Euclid, which state them in System E (Avigad, Dean, and Mumma, "A formal system for Euclid's Elements", *Review of Symbolic Logic*, 2009), through its library `SystemE`, ported from [LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid) (MIT).

The directory is a module (`mathkick.mod`, `module euclid`):

| Package | Contents |
|:---|:---|
| [systeme](systeme) | the sorts, relations, and inference rules of System E that the propositions use, as axioms; the rules that conclude facts are `@forward` |
| [book1](book1) | Book I: Proposition 1 and 1′ |
| [model](model) | a model of `systeme`: the plane over an ordered field with square roots, where each axiom is a theorem |

```
mkick prove examples/euclid/...
```

`TestEuclid` in `cmd/mkick` checks the packages, with no errors and no `sorry`. `#axioms` lists the rules of System E each proposition uses.

## The model

The axioms of `systeme` are taken on trust, and a slip in copying one could make them contradict each other. The package `model` shows that they do not, relative to a field: it defines points as pairs of coordinates, lines by equations, circles by a centre and a positive radius, and `Len` by the theorem of Pythagoras, over any `EuclideanField`, a linearly ordered field with square roots of its non-negative elements. Each axiom is then a theorem of the same name, which depends on no axiom.

`TestEuclidModel` in `cmd/mkick` keeps the two packages together. It replaces each constant of `systeme` by the model's, and has the kernel check that each axiom's type becomes the type of the model's theorem, that the definitions agree, and that the proofs of `book1` still hold, now about the model. When a proposition needs a new axiom, add its theorem to `model`: the test fails until it is there.

What is left to trust is that such a field exists. The real numbers are one, and so are the constructible numbers, but neither is built here: `std/rat` has no square root of 2.

## From Lean

A proof has the shape of the Lean one:

```go
theorem Proposition1(
    a, b Point,
    AB Line,
    h DistinctPointsOnLine(a, b, AB),
) ∃(c Point) Len(c, a) == Len(a, b) ∧
    Len(c, b) == Len(a, b) ∧
    ¬c.OnLine(AB) {
    BCD, ... := CircleFromPoints(a, b, ...)
    ACE, ... := CircleFromPoints(b, a, ...)
    c, ... := IntersectionCircles(BCD, ACE, ...)
    exists c
    saturate
}
```

| Lean | Mathkick |
|:---|:---|
| `axiom Point : Type` | `axiom Point() Type` |
| `opaque Point.onLine : Point → Line → Prop` | `axiom (p Point) OnLine(L Line) Prop` |
| `abbrev distinctPointsOnLine …` | `func DistinctPointsOnLine(…) Prop { … }` |
| `ℝ`, the lengths | `Real`, an axiomatized `LinearOrderedField`, so that `linarith` works |
| `\|(a─b)\|` | `Len(a, b)` |
| `∀ (a b : Point) (AB : Line), h → …` | parameters `(a, b Point, AB Line, h …)` |
| `∃ c : Point, p ∧ q ∧ ¬r` | `∃(c Point) p ∧ q ∧ ¬r`, which `mkick fmt` writes `exists(c Point) p && q && !r` |
| an axiom's hypotheses joined by `∧` | separate parameters |
| `euclid_intros` | nothing: `saturate` takes the hypotheses apart |
| `euclid_apply circle_from_points a b as BCD` | `BCD, ... := CircleFromPoints(a, b, ...)`: the hypotheses are proved, and the facts named `h1`, `h2`, … |
| `use c` | `exists c` |
| `euclid_finish` | `saturate`, with the `@forward` rules of `systeme` |

`saturate` derives the facts that `euclid_finish` finds: that the circles meet, that `c` is neither `a` nor `b` (by refuting `c == a` with the metric rules and `linarith`), and that `c` is off `AB` (by the three cases of `BetweenPoints`). Its proof is a term, which the kernel checks.

## Gaps

| Lean | Rule | Written as |
|:---|:---|:---|
| `\|(a─b)\|` | `\|` is bitwise or, and `─` is not a token (spec §4.6) | `Len(a, b)` |
| `α`, `β` for circles | `α` looks like `a`, a warning (spec §4.4.1) | `C1`, `C2`, or Euclid's `BCD`, `ACE` |
| an instance given as an axiom | an instance is a literal (spec §6.8) | `RealField` lists the members of the axiom `realField` |
| the metric reasoning of `euclid_finish`, which knows that distinct points are at a positive distance | `linarith` does not use `!=` | the lemma `LenPos`, a `@forward` rule proved from `zero_segment_if` and `segment_gte_zero` |
