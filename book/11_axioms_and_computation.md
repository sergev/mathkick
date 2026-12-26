# Axioms and Computation

We have seen that the version of the Calculus of Constructions that has been implemented in Mathkick includes dependent function types, inductive types, and a hierarchy of universes that starts with an impredicative, proof-irrelevant `Prop` at the bottom. In this chapter, we consider ways of extending it with additional axioms and rules. Extending a foundational system in such a way is often convenient; it can make it possible to prove more theorems, as well as make it easier to prove theorems that could have been proved otherwise. But there can be negative consequences of adding additional axioms, consequences which may go beyond concerns about their correctness. In particular, the use of axioms bears on the computational content of definitions and theorems, in ways we will explore here.

Mathkick is designed to support both computational and classical reasoning. Users that are so inclined can stick to a "computationally pure" fragment, which guarantees that closed expressions in the system evaluate to canonical normal forms. In particular, any closed computationally pure expression of type `Nat`, for example, will reduce to a numeral.

On top of the underlying framework of universes, dependent function types, and inductive types, three additional components are available:

- the axiom of propositional extensionality, `Propext`, in the package `std/logic`
- a quotient construction, built into the kernel, whose axiom `Quot.Sound` implies function extensionality
- a choice principle, `Choice`, in the package `std/classical`, which produces data from an existential proposition

Using a clever trick (known as Diaconescu's theorem), one can use propositional extensionality, function extensionality, and choice to derive the law of the excluded middle.

All three can block evaluation: a closed term of type `Nat` that uses them to produce data may no longer evaluate to a numeral. You can always find out which axioms a definition or a theorem depends on, with the directive `#axioms`:

```go
import "std/classical"

#axioms Nat.AddComm  // Nat.AddComm depends on no axioms
#axioms Funext       // Funext depends on axioms: Quot.Sound
#axioms classical.Em // classical.Em depends on axioms: Quot.Sound, classical.Choice, logic.Propext
```

## Historical and Philosophical Context

For most of its history, mathematics was essentially computational: geometry dealt with constructions of geometric objects, algebra was concerned with algorithmic solutions to systems of equations, and analysis provided means to compute the future behavior of systems evolving over time. From the proof of a theorem to the effect that "for every `x`, there is a `y` such that ...", it was generally straightforward to extract an algorithm to compute such a `y` given `x`.

In the nineteenth century, however, increases in the complexity of mathematical arguments pushed mathematicians to develop new styles of reasoning that suppress algorithmic information and invoke descriptions of mathematical objects that abstract away the details of how those objects are represented. The goal was to obtain a powerful "conceptual" understanding without getting bogged down in computational details, but this had the effect of admitting mathematical theorems that are simply *false* on a direct computational reading.

There is still fairly uniform agreement today that computation is important to mathematics. But there are different views as to how best to address computational concerns. From a *constructive* point of view, it is a mistake to separate mathematics from its computational roots; every meaningful mathematical theorem should have a direct computational interpretation. From a *classical* point of view, it is more fruitful to maintain a separation of concerns: we can use one language and body of methods to write computer programs, while maintaining the freedom to use nonconstructive theories and methods to reason about them. Mathkick is designed to support both of these approaches. Most of the library is developed constructively, but the system also provides support for carrying out classical mathematical reasoning.

Computationally, the purest part of dependent type theory avoids the use of `Prop` entirely. Inductive types and dependent function types can be viewed as data types, and terms of these types can be "evaluated" by applying reduction rules until no more rules can be applied. In principle, any closed term (that is, term with no free variables) of type `Nat` should evaluate to a numeral.

Introducing a proof-irrelevant `Prop` represents a first step towards separation of concerns. The intention is that proofs should play no role in computation, and so the particular construction of a proof is "irrelevant" in that sense. One can still define computational objects that incorporate proofs; the point is that these elements can help us reason about the effects of the computation, but do not influence its result. Proofs are not entirely innocuous, however. They include proofs of equations `s == t`, and such equations can be used as casts, to type check terms. Below, we will see examples of how such casts can block computation in the system.

Having adopted a proof-irrelevant `Prop`, one might consider it legitimate to use, for example, the law of the excluded middle, `p || !p`, where `p` is any proposition. As long as it is only used in proofs, it does no harm to the evaluation of data. It is only the choice principle discussed [below](#choice) that completely erases the distinction between the proof-irrelevant and data-relevant parts of the theory.

## Propositional Extensionality

Propositional extensionality is the following axiom:

```go
axiom MyPropext[a, b Prop](h a <-> b) a == b
```

It asserts that when two propositions imply one another, they are actually equal. This is consistent with set-theoretic interpretations in which any proposition is either empty or the singleton set {∗}, for some distinguished element ∗. The axiom has the effect that equivalent propositions can be substituted for one another in any context:

```go
import "std/logic"

theorem Thm1(a, b, c, d, e Prop, h a <-> b) (c && a && d -> e) <-> (c && b && d -> e) {
    rewrite logic.Propext(h)
}

theorem Thm2(a, b Prop, p func(Prop) Prop, h a <-> b, h1 p(a)) p(b) {
    rewrite <-logic.Propext(h)
    exact h1
}
```

The first example could be proved more laboriously without the axiom, using the fact that the propositional connectives respect propositional equivalence. The second example represents a more essential use of it. In fact, it is equivalent to `Propext` itself, a fact which we encourage you to prove.

## Function Extensionality

Similar to propositional extensionality, function extensionality asserts that any two functions that agree on all their inputs are equal:

```go
#check Funext
// Funext[u, v Level, A Sort(u), B A -> Sort(v), f, g func(x A) B(x)](h func(x A) f(x) == g(x)) f == g
```

From a classical, set-theoretic perspective, this is exactly what it means for two functions to be equal. This is known as an "extensional" view of functions. From a constructive perspective, however, it is sometimes more natural to think of functions as algorithms, or computer programs, that are presented in some explicit way. It is certainly the case that two computer programs can compute the same answer for every input despite the fact that they are syntactically quite different. In much the same way, you might want to maintain a view of functions that does not force you to identify two functions that have the same input / output behavior. This is known as an "intensional" view of functions.

In fact, function extensionality follows from the existence of quotients, which we describe in the next section. In the prelude, therefore, `Funext` is a theorem, [proved from the quotient construction](../std/prelude/funext.math). The tactic `funext x` applies it.

Suppose that we define `Set[A]` to denote the type of subsets of `A`, essentially identifying subsets with predicates. By combining `Funext` and `Propext`, we obtain an extensional theory of such sets. We can then proceed to define the empty set and set intersection, for example, and prove set identities:

```go
import "std/logic"

type Set[A Type] = func(A) Prop

var [A Type]

func Mem(x A, s Set[A]) Prop { s(x) }

theorem SetExt[s, t Set[A]](h forall(x A) Mem(x, s) <-> Mem(x, t)) s == t {
    exact Funext(func(x A) { logic.Propext(h(x)) })
}

func Empty() Set[A] { func(_ A) { False } }

func Inter(s, t Set[A]) Set[A] { func(x A) { Mem(x, s) && Mem(x, t) } }

theorem InterSelf(s Set[A]) Inter(s, s) == s {
    apply SetExt
    intro x
    constructor
    { intro {h, _}; exact h }
    { intro h; exact {h, h} }
}

theorem InterEmpty(s Set[A]) Inter(s, Empty) == Empty {
    apply SetExt
    intro x
    constructor
    { intro {_, h}; exact h }
    { intro h; contradiction }
}

theorem InterComm(s, t Set[A]) Inter(s, t) == Inter(t, s) {
    apply SetExt
    intro x
    constructor
    all { intro {h1, h2}; exact {h2, h1} }
}
```

The following is an example of how function extensionality blocks computation:

```go
func F(x Nat) Nat { x }
func G(x Nat) Nat { 0 + x }

theorem FEqG() F == G {
    exact Funext(func(x Nat) { x.ZeroAdd().Symm() })
}

func Val() Nat { Eq.Rec[motive: func(_ func(Nat) Nat, _ F == _) { Nat }](0, FEqG) }

#eval Val // Eq.Rec(0)(FEqG)
```

First, we show that the two functions `F` and `G` are equal using function extensionality, and then we cast `0` of type `Nat` by replacing `F` by `G` in the type. Of course, the cast is vacuous, because `Nat` does not depend on `F`. But that is enough to do the damage: under the computational rules of the system, we now have a closed term of type `Nat` that does not reduce to a numeral. In this case, we may be tempted to reduce the expression to `0`. But in nontrivial examples, eliminating a cast changes the type of the term, which might make an ambient expression type incorrect. In a similarly contrived way, `Propext` can get in the way of a computation.

Current research programs, including work on *observational type theory* and *cubical type theory*, aim to extend type theory in ways that permit reductions for casts involving function extensionality, quotients, and more. But the solutions are not so clear-cut, and the rules of Mathkick's underlying calculus do not sanction such reductions.

In practice, this is rarely a problem. An axiom that is only used in proofs does not matter for the evaluation of data; it does when the data itself is cast along an equation proved with the axiom.

## Quotients

Let `A` be any type, and let `r` be an equivalence relation on `A`. It is mathematically common to form the "quotient" `A / r`, that is, the type of elements of `A` "modulo" `r`. Set theoretically, one can view `A / r` as the set of equivalence classes of `A` modulo `r`. If `f` is any function from `A` to `B` that respects the equivalence relation in the sense that for every `x` and `y`, `r(x, y)` implies `f(x) == f(y)`, then `f` "lifts" to a function `f'` from `A / r` to `B` defined on each equivalence class [`x`] by `f'`([`x`]) `== f(x)`. The kernel extends the Calculus of Constructions with additional constants that perform exactly these constructions, and installs this last equation as a definitional reduction rule.

In its most basic form, the quotient construction does not even require `r` to be an equivalence relation. The following constants are built in:

```go
#check Quot
// Quot[u Level, A Sort(u)](x A -> A -> Prop) Sort(u)
#check Quot.Mk
// Quot.Mk[u Level, A Sort(u)](r A -> A -> Prop, a A) Quot(r)
#check Quot.Ind
// Quot.Ind[u Level, A Sort(u), r A -> A -> Prop, B Quot(r) -> Prop](mk func(a A) B(Quot.Mk(r, a)), q Quot(r)) B(q)
#check Quot.Lift
// Quot.Lift[u, v Level, A Sort(u), r A -> A -> Prop, B Sort(v)](f A -> B, x func(a, b A) r(a, b) -> f(a) == f(b), x1 Quot(r)) B
```

The first one forms a type `Quot(r)` given any binary relation `r` on a type `A`. The second maps `A` to `Quot(r)`, so that if `a` is an element of `A`, then `Quot.Mk(r, a)` is an element of `Quot(r)`. The third principle, `Quot.Ind`, says that every element of `Quot(r)` is of this form. As for `Quot.Lift`, given a function `f` from `A` to `B`, if `h` is a proof that `f` respects the relation `r`, then `Quot.Lift(f, h)` is the corresponding function on `Quot(r)`. The idea is that for each element `a` in `A`, this function maps `Quot.Mk(r, a)` (the `r`-class containing `a`) to `f(a)`, wherein `h` shows that this function is well defined. In fact, the computation principle is a reduction rule, as the proof below makes clear.

```go
func Mod7Rel(x, y Nat) Prop { x % 7 == y % 7 }

#check Quot(Mod7Rel)       // Quot(Mod7Rel) : Type
#check Quot.Mk(Mod7Rel, 4) // Quot.Mk(Mod7Rel, 4) : Quot(Mod7Rel)

func F(x Nat) Bool { decide(x % 7 == 0) }

theorem FRespects(x, y Nat, h Mod7Rel(x, y)) F(x) == F(y) {
    unfold F
    rewrite h
}

theorem LiftMk(x Nat) Quot.Lift(F, FRespects, Quot.Mk(Mod7Rel, x)) == F(x) {
    rfl
}

#eval Quot.Lift(F, FRespects, Quot.Mk(Mod7Rel, 14)) // true
```

The four constants, `Quot`, `Quot.Mk`, `Quot.Ind`, and `Quot.Lift` in and of themselves are not very strong. You can check that `Quot.Ind` is satisfied if we take `Quot(r)` to be simply `A`, and take `Quot.Lift` to be the identity function (ignoring `h`). For that reason, these four constants are not viewed as additional axioms. They are, like inductively defined types and the associated constructors and recursors, viewed as part of the logical framework.

What makes the `Quot` construction into a bona fide quotient is the following additional axiom:

```go
#check Quot.Sound
// Quot.Sound[u Level, A Sort(u), r A -> A -> Prop, a, b A](x r(a, b)) Quot.Mk(r, a) == Quot.Mk(r, b)
```

This is the axiom that asserts that any two elements of `A` that are related by `r` become identified in the quotient. If a theorem or definition makes use of `Quot.Sound`, it will show up in the output of `#axioms`.

Of course, the quotient construction is most commonly used in situations when `r` is an equivalence relation. Given `r` as above, if we define `r'` according to the rule that `r'(a, b)` holds if and only if `Quot.Mk(r, a) == Quot.Mk(r, b)`, then it's clear that `r'` is an equivalence relation. The axiom `Quot.Sound` says that `r(a, b)` implies `r'(a, b)`. Using `Quot.Lift` and `Quot.Ind`, we can show that `r'` is the smallest equivalence relation containing `r`, in the sense that if `r''` is any equivalence relation containing `r`, then `r'(a, b)` implies `r''(a, b)`. In particular, if `r` was an equivalence relation to start with, then for all `a` and `b` we have `r(a, b)` if and only if `r'(a, b)`.

To support this common use case, we can define the notion of a *setoid*, which is simply a type with an associated equivalence relation:

```go
import "std/logic" // for the examples below

type Equivalence[A Type, r func(A, A) Prop] struct Prop {
    refl  forall(x A) r(x, x)
    symm  forall[x, y A]() r(x, y) -> r(y, x)
    trans forall[x, y, z A]() r(x, y) -> r(y, z) -> r(x, z)
}

type Setoid[A Type] interface {
    r(x, y A) Prop
    iseqv Equivalence[A, r]
}

func Quotient[A Type](s Setoid[A]) Type { Quot(s.r) }
```

To illustrate the use of quotients, let us define the type of *unordered* pairs of elements of a type `A` as a quotient of the type `Prod[A, A]`. First, we define the relevant equivalence relation:

<!-- continue -->
```go
var [A Type, p1, p2, p3 Prod[A, A]]

func Eqv(p, q Prod[A, A]) Prop {
    (p.fst == q.fst && p.snd == q.snd) || (p.fst == q.snd && p.snd == q.fst)
}
```

The next step is to prove that `Eqv` is in fact an equivalence relation, which is to say, it is reflexive, symmetric and transitive. We can prove these three facts by using `cases` to break the hypotheses into pieces that are then reassembled to produce the conclusion.

<!-- continue -->
```go
theorem EqvRefl(p Prod[A, A]) Eqv(p, p) {
    exact Or.Inl({Eq.Refl, Eq.Refl})
}

theorem EqvSymm(h Eqv(p1, p2)) Eqv(p2, p1) {
    cases h {
    case Inl(h): left; exact {h.left.Symm(), h.right.Symm()}
    case Inr(h): right; exact {h.right.Symm(), h.left.Symm()}
    }
}

theorem EqvTrans(h1 Eqv(p1, p2), h2 Eqv(p2, p3)) Eqv(p1, p3) {
    cases h1 {
    case Inl(h1):
        cases h2 {
        case Inl(h2): left; exact {h1.left.Trans(h2.left), h1.right.Trans(h2.right)}
        case Inr(h2): right; exact {h1.left.Trans(h2.left), h1.right.Trans(h2.right)}
        }
    case Inr(h1):
        cases h2 {
        case Inl(h2): right; exact {h1.left.Trans(h2.right), h1.right.Trans(h2.left)}
        case Inr(h2): left; exact {h1.left.Trans(h2.right), h1.right.Trans(h2.left)}
        }
    }
}
```

Now that we have proved that `Eqv` is an equivalence relation, we can construct a `Setoid[Prod[A, A]]`, and use it to define the type `UProd(A)` of unordered pairs. We write `MkU(a1, a2)` for the unordered pair of `a1` and `a2`. We can easily prove that `MkU(a1, a2) == MkU(a2, a1)` using `Quot.Sound`, since the two ordered pairs are related by `Eqv`.

<!-- continue -->
```go
instance UProdSetoid Setoid[Prod[A, A]] {
    r:     Eqv,
    iseqv: {EqvRefl, EqvSymm, EqvTrans},
}

func UProd(T Type) Type { Quotient(UProdSetoid[T]) }

func MkU(a1, a2 A) UProd(A) { Quot.Mk(Eqv, Prod{a1, a2}) }

theorem MkEqMk(a1, a2 A) MkU(a1, a2) == MkU(a2, a1) {
    exact Quot.Sound(Or.Inr({Eq.Refl, Eq.Refl}))
}
```

To complete the example, given an element `x` of `A` and an unordered pair `u`, we define the proposition `MemU(x, u)` which should hold if `x` is one of the elements of `u`. First, we define a similar proposition `MemFn(x, p)` on (ordered) pairs; then we show that `MemFn` respects the equivalence relation `Eqv` with the lemma `MemRespects`. This is a common idiom.

<!-- continue -->
```go
func MemFn(x A, p Prod[A, A]) Prop { x == p.fst || x == p.snd }

theorem MemRespects(x A, h Eqv(p1, p2)) MemFn(x, p1) == MemFn(x, p2) {
    unfold MemFn
    cases h {
    case Inl(e): rewrite e.left, e.right
    case Inr(e): rewrite e.left, e.right, logic.OrComm
    }
}

func MemU(x A, u UProd(A)) Prop {
    Quot.Lift(MemFn(x), func(q1, q2 Prod[A, A], h Eqv(q1, q2)) { MemRespects(x, h) }, u)
}

theorem MemMkLeft(x, y A) MemU(x, MkU(x, y)) { exact Or.Inl(Eq.Refl) }

theorem MemMkRight(x, y A) MemU(y, MkU(x, y)) { exact Or.Inr(Eq.Refl) }

theorem MemOrMemOfMemMk(x, y, z A, h MemU(z, MkU(x, y))) z == x || z == y { exact h }
```

We close this section with some hints as to why the quotient construction implies function extensionality. It is not hard to show that extensional equality on functions from `A` to `B` is an equivalence relation, and so we can consider the type of functions "up to equivalence." Of course, application respects that equivalence in the sense that if `f1` is equivalent to `f2`, then `f1(a)` is equal to `f2(a)`. Thus application gives rise to a function `app` which takes an equivalence class and an argument. But for every `f`, `app` of the class of `f` is definitionally equal to `func(x A) { f(x) }`, which is in turn definitionally equal to `f`. So, when `f1` and `f2` are extensionally equal, we have the following chain of equalities:

```go
theorem FunextQuot[A Type, B func(A) Type](f1, f2 func(x A) B(x), h forall(x A) f1(x) == f2(x)) f1 == f2 {
    eqv := func(f, g func(x A) B(x)) { forall(x A) f(x) == g(x) }
    app := func(q Quot(eqv), x A) {
        Quot.Lift(func(k func(x A) B(x)) { k(x) }, func(k1, k2 func(x A) B(x), e eqv(k1, k2)) { e(x) }, q)
    }
    calc {
        f1 == app(Quot.Mk(eqv, f1)) : Eq.Refl
        _ == app(Quot.Mk(eqv, f2))  : CongrArg(app, Quot.Sound[r: eqv](h))
        _ == f2                     : Eq.Refl
    }
}
```

## Choice

To state the final axiom defined in the standard library, we need the type `Nonempty`, which is defined in the prelude as follows, for a type `A` in any universe:

```go
type MyNonempty[A Type] inductive Prop {
    Intro(x A)
}
```

Because `Nonempty[A]` is a proposition and its constructor contains data, it can only eliminate to `Prop`. In fact, `Nonempty[A]` is equivalent to `exists(x A) True`:

```go
theorem NonemptyIff[A Type]() Nonempty[A] <-> exists(x A) True {
    constructor
    {
        intro h
        cases h {
        case Intro(x): exact {x, True.Intro}
        }
    }
    { intro {x, _}; exact Nonempty.Intro(x) }
}
```

Our axiom of choice is now expressed simply as follows:

```go
axiom MyChoice[u Level, A Sort(u)](h Nonempty[A]) A
```

Given only the assertion `h` that `A` is nonempty, `Choice(h)` magically produces an element of `A`. Of course, this blocks any meaningful computation: by the interpretation of `Prop`, `h` contains no information at all as to how to find such an element. The evaluation stops at the axiom:

```go
import "std/classical"

func Some() Nat { classical.Choice(Nonempty.Intro(5)) }

#eval Some // classical.Choice(Nonempty.Intro(5))
```

The axiom is found in the package `std/classical`, so its full name is `classical.Choice`. The choice principle is equivalent to the principle of *indefinite description*, which produces an element with a property from the fact that one exists, together with the proof. In the same package, the function `Choose` and the theorem `ChooseSpec` decompose the two parts of the result:

```go
import "std/classical"

#check classical.IndefiniteDescription
// classical.IndefiniteDescription[u Level, A Sort(u), p A -> Prop](h exists(x A) p(x)) PSigma[A, p]
#check classical.Choose
// classical.Choose[u Level, A Sort(u), p A -> Prop](h exists(x A) p(x)) A
#check classical.ChooseSpec
// classical.ChooseSpec[u Level, A Sort(u), p A -> Prop](h exists(x A) p(x)) p(classical.Choose(h))
```

The choice principle also erases the distinction between the property of being `Nonempty` and the more constructive property of being `Inhabited`:

```go
import "std/classical"

func InhabitedOfNonempty[A Type](h Nonempty[A]) Inhabited[A] {
    {Default: classical.Choice(h)}
}
```

In the next section, we will see that `Propext`, `Funext`, and `Choice`, taken together, imply the law of the excluded middle and the decidability of all propositions. Using those, one can strengthen the principle of indefinite description: assuming only that the type `A` is nonempty, we can produce an element of `A` that satisfies `p` if there is one. This function is conventionally known as *Hilbert's epsilon function*:

```go
import "std/classical"

func Epsilon[A Type, _ Inhabited[A]](p func(A) Prop) A {
    if h := exists(x A) p(x) { classical.Choose(h) } else { Inhabited.Default }
}

theorem EpsilonSpec[A Type, _ Inhabited[A]](p func(A) Prop, h exists(x A) p(x)) p(Epsilon(p)) {
    unfold Epsilon
    rewrite DitePos(_, _, _, h)
    exact classical.ChooseSpec(h)
}
```

## The Law of the Excluded Middle

The law of the excluded middle states that `p || !p` holds for every proposition `p`. [Diaconescu's theorem](https://en.wikipedia.org/wiki/Diaconescu%27s_theorem) states that the axiom of choice is sufficient to derive the law of excluded middle. More precisely, it shows that the law of the excluded middle follows from `Choice`, `Propext`, and `Funext`. We sketch the proof that is found in the standard library.

```go
import (
    "std/classical"
    "std/logic"
)

theorem Em(p Prop) p || !p {
    var exU exists(x Prop) x == True || p = {True, Or.Inl(Eq.Refl)}
    var exV exists(x Prop) x == False || p = {False, Or.Inl(Eq.Refl)}
    u := classical.Choose(exU)
    v := classical.Choose(exV)
    var uDef u == True || p = classical.ChooseSpec(exU)
    var vDef v == False || p = classical.ChooseSpec(exV)
    var notUvOrP u != v || p = proof {
        cases uDef {
        case Inr(h): right; exact h
        case Inl(hut):
            cases vDef {
            case Inr(h): right; exact h
            case Inl(hvf):
                left
                intro huv
                rewrite hut, hvf at huv
                rewrite <-huv
                exact True.Intro
            }
        }
    }
    var pImpliesUv p -> u == v = proof {
        intro hp
        var hpred func(x Prop) { x == True || p } == func(x Prop) { x == False || p } = proof {
            funext x
            exact logic.Propext(Iff{func(_ x == True || p) { Or.Inr(hp) }, func(_ x == False || p) { Or.Inr(hp) }})
        }
        exact ChooseEq(hpred, exU, exV)
    }
    cases notUvOrP {
    case Inl(hne): right; exact logic.Mt(pImpliesUv, hne)
    case Inr(h):   left; exact h
    }
}

theorem ChooseEq[u Level, X Sort(u), q1, q2 func(X) Prop](h q1 == q2, e1 exists(x X) q1(x), e2 exists(x X) q2(x)) classical.Choose(e1) == classical.Choose(e2) {
    exact switch h {
    case Refl: Eq.Refl
    }
}
```

The proof considers two predicates on propositions: "`x` is `True`, or `p` holds", and "`x` is `False`, or `p` holds". If `p` is true, then every proposition satisfies both. If `p` is false, then only `True` satisfies the first, and only `False` the second.

Each predicate is satisfied by some proposition, as `exU` and `exV` show. So we can use `Choose` to choose an element from each: `u` and `v`. Each of their properties is a disjunction, so `uDef` and `vDef` represent four cases. In one of these cases, `u` is `True` and `v` is `False`, and in all the other cases, `p` is true. Thus we have `notUvOrP`.

On the other hand, if `p` is true, then, by function extensionality and propositional extensionality, the two predicates are equal. By the definition of `u` and `v`, this implies that they are equal as well, which is `pImpliesUv`. The lemma `ChooseEq` states that equal predicates choose the same element. Putting these last two facts together yields the desired conclusion.

Consequences of excluded middle include double-negation elimination, proof by cases, and proof by contradiction, all of which are described in the section on [classical logic](03_propositions_and_proofs.md#classical-logic). The law of the excluded middle and propositional extensionality imply propositional completeness:

```go
import (
    "std/classical"
    "std/logic"
)

theorem PropComplete(p Prop) p == True || p == False {
    cases classical.Em(p) {
    case Inl(ha): left; exact logic.Propext(Iff{func(_ p) { True.Intro }, func(_ True) { ha }})
    case Inr(hn): right; exact logic.Propext(Iff{hn, func(h False) { switch h {} }})
    }
}
```

Together with choice, we also get the stronger principle that every proposition is decidable. In contrast to `p || !p`, which can only eliminate to `Prop`, the type `Decidable[p]` can eliminate to any type. It is this data that is needed to write an if-then-else expression. The package `std/classical` provides an instance of `Decidable[p]` for every proposition `p`; see the discussion in [Decidable Propositions](10_type_classes.md#decidable-propositions).

As an example of classical reasoning, we use `Choose` to show that if a function `f` from `A` to `B` is injective and `A` is inhabited, then `f` has a left inverse. To define the left inverse `Linv`, we use a dependent if-then-else expression. In the definition, choice is used twice: first, to show that `exists(x A) f(x) == y` is "decidable," and then to choose an `x` such that `f(x) == y`.

```go
import "std/classical"

func Linv[A, B Type, _ Inhabited[A]](f func(A) B, y B) A {
    if ex := exists(x A) f(x) == y { classical.Choose(ex) } else { Inhabited.Default }
}

theorem LinvComp[A, B Type, _ Inhabited[A]](f func(A) B, inj forall[x, y A]() f(x) == f(y) -> x == y, x A) Linv(f, f(x)) == x {
    var ex exists(x1 A) f(x1) == f(x) = {x, Eq.Refl}
    unfold Linv
    rewrite DitePos(_, _, _, ex)
    exact inj(classical.ChooseSpec(ex))
}
```

From a classical point of view, `Linv` is a function. From a constructive point of view, it is unacceptable; because there is no way to implement such a function in general, the construction is not informative.
