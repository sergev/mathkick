# Euclid's Elements in System E

Most of these packages port propositions of Euclid's *Elements* from the Lean proofs of Elements-of-Euclid, which state them in System E (Avigad, Dean, and Mumma, "A formal system for Euclid's Elements", *Review of Symbolic Logic*, 2009), through its library `SystemE`, ported from [LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid) (MIT).

The directory is a module (`mathkick.mod`, `module euclid`):

| Package | Contents |
|:---|:---|
| [systeme](systeme) | the sorts, relations, and inference rules of System E that the propositions use, as axioms; the rules that conclude facts are `@forward` |
| [book1](book1) | Book I: Proposition 1 and 1′ |
| [model](model) | a model of `systeme`: the plane over an ordered field with square roots, where each axiom is a theorem |
| [tarski](tarski) | Tarski's axioms, as interfaces; the elementary theory of congruence and betweenness; Proposition 1 from these axioms |
| [tarski/plane](tarski/plane) | the plane of `model` as an instance of these interfaces |

```
mkick prove examples/euclid/...
```

`TestEuclid` in `cmd/mkick` checks the packages, with no errors and no `sorry`. `#axioms` lists the rules of System E each proposition uses.

## Tarski's axioms

The package `tarski` is a second foundation, independent of System E, after W. Schwabhäuser, W. Szmielew, and A. Tarski, *Metamathematische Methoden in der Geometrie* (1983), "SST". Its only objects are points, with two relations: `Bet(a, b, c)`, b is on the segment ac, ends included, and `Cong(a, b, c, d)`, the segments ab and cd are congruent. Lines and circles are not objects.

The axioms are laws of interfaces, so theorems hold in every model, and `#axioms` lists none:

| Interface | SST | Laws |
|:---|:---|:---|
| `Tarski[P]` | 1-3 | `CongSwap`, `CongInner`, `CongIdentity` |
| | 4 | `SegmentConstruction` |
| | 5 | `FiveSegment` |
| | 6 | `BetIdentity` |
| | 7 | `InnerPasch` |
| | | `EqOrNe` |
| `TarskiPlane[P]`, with `Tarski[P]` | 8, 9 | `LowerDim`, `UpperDim` |
| `TarskiEuclidean[P]`, with `TarskiPlane[P]` | 10 | `Euclid` |
| `CircleContinuity[P]`, with `Tarski[P]` | | `CircleCircle` |

- **`EqOrNe`** says that two points are equal or not. Tarski's logic is classical, and the proofs here are constructive, so what they need of excluded middle is a law.
- **`CircleCircle`** says that two circles meet if one has a point inside the other and a point outside it. It is the continuity that Proposition 1 uses.
- **`Continuity`**, axiom 11, is only stated, and no theorem uses it. It quantifies over all predicates, so it is stronger than Tarski's schema of first-order formulas. The plane over a field with square roots need not satisfy it.

`congruence.math` and `betweenness.math` prove the main laws of chapters 2 and 3 of SST, and `prop01.math` proves Proposition 1. `tarski/plane` proves each axiom but `Continuity` in the plane over any `EuclideanField`, so the axioms are consistent if there is such a field, as for System E below. `TestTarski` checks that neither package depends on an axiom.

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
