# Quantifiers and Equality

The last chapter introduced you to methods that construct proofs of statements involving the propositional connectives. In this chapter, we extend the repertoire of logical constructions to include the universal and existential quantifiers, and the equality relation.

## The Universal Quantifier

If `A` is any type, we can represent a unary predicate `p` on `A` as an object of type `A -> Prop`. In that case, given `x` of type `A`, `p(x)` denotes the assertion that `p` holds of `x`. Similarly, an object `r` of type `A -> A -> Prop` denotes a binary relation on `A`: `r(x, y)` denotes the assertion that `x` is related to `y`.

The universal quantifier, `forall(x A) p(x)`, denotes the assertion that `p(x)` holds for every `x` of type `A`. As with the propositional connectives, in systems of natural deduction, "forall" is governed by an introduction and an elimination rule. Informally, the introduction rule states:

> Given a proof of `p(x)`, in a context where `x` of type `A` is arbitrary, we obtain a proof of `forall(x A) p(x)`.

The elimination rule states:

> Given a proof of `forall(x A) p(x)` and any term `t` of type `A`, we obtain a proof of `p(t)`.

As was the case for implication, the propositions-as-types interpretation now comes into play. Remember the introduction and elimination rules for dependent function types:

> Given a term `t` of type `B(x)`, in a context where `x` of type `A` is arbitrary, `func(x A) { t }` has type `func(x A) B(x)`.

> Given a term `s` of type `func(x A) B(x)` and any term `t` of type `A`, `s(t)` has type `B(t)`.

If we replace `func(x A) B(x)` with `forall(x A) p(x)`, where `p(x)` is a proposition, we can read these as the correct rules for building proofs involving the universal quantifier.

The Calculus of Constructions therefore identifies dependent function types with forall-expressions in this way: `forall(x A) p` is nothing more than alternative notation for `func(x A) p`, more natural when `p` is a proposition. Typically, the expression `p` depends on `x`. We can think of an implication `p -> q` between propositions as the special case in which `q` does not depend on the proof of `p`.

Here is an example of how the propositions-as-types correspondence gets put into practice.

```go
var [A Type]
var p, q func(A) Prop

theorem AllLeft() (forall(x A) p(x) && q(x)) -> forall(y A) p(y) {
    exact func(h forall(x A) p(x) && q(x), y A) { h(y).left }
}
```

As a notational convention, we give the universal quantifier the widest scope possible, so parentheses are needed to limit the quantifier over `x` to the hypothesis in the example above. The canonical way to prove `forall(y A) p(y)` is to take an arbitrary `y`, and prove `p(y)`. This is the introduction rule. Now, given that `h` has type `forall(x A) p(x) && q(x)`, the expression `h(y)` has type `p(y) && q(y)`. This is the elimination rule. Taking the left conjunct gives the desired conclusion, `p(y)`.

Remember that expressions that differ up to renaming of bound variables are considered to be equivalent. So we could have used the same variable, `x`, in both the hypothesis and the conclusion, and another one, `z`, in the proof:

<!-- continue -->
```go
theorem AllLeft2() (forall(x A) p(x) && q(x)) -> forall(x A) p(x) {
    exact func(h, z) { h(z).left }
}
```

As another example, here is how we can express the fact that a relation `r` is transitive:

```go
var [A Type]
var r func(A, A) Prop
var transR forall(x, y, z A) r(x, y) -> r(y, z) -> r(x, z)
var a, b, c A
var hab r(a, b)
var hbc r(b, c)

#check transR                    // transR : func(x, y, z A) r(x, y) -> r(y, z) -> r(x, z)
#check transR(a, b, c)           // transR(a, b, c) : r(a, b) -> r(b, c) -> r(a, c)
#check transR(a, b, c, hab)      // transR(a, b, c, hab) : r(b, c) -> r(a, c)
#check transR(a, b, c, hab, hbc) // transR(a, b, c, hab, hbc) : r(a, c)
```

Think about what is going on here. When we instantiate `transR` at the values `a`, `b`, `c`, we end up with a proof of `r(a, b) -> r(b, c) -> r(a, c)`. Applying this to the hypothesis `hab`, we get a proof of the implication `r(b, c) -> r(a, c)`. Finally, applying it to the hypothesis `hbc` yields a proof of the conclusion `r(a, c)`.

It can be tedious to supply the arguments `a`, `b`, and `c`, when they can be inferred from `hab` and `hbc`. For that reason, it is common to make them implicit. The empty parentheses are required, as in the declaration of a function with implicit parameters only:

```go
var [A Type]
var r func(A, A) Prop
var transR forall[x, y, z A]() r(x, y) -> r(y, z) -> r(x, z)
var a, b, c A
var hab r(a, b)
var hbc r(b, c)

#check transR(hab, hbc) // transR(hab, hbc) : r(a, c)
```

Here is an example of how we can carry out elementary reasoning with an equivalence relation:

```go
var [A Type, r func(A, A) Prop]

theorem Chain(
    symmR forall[x, y A]() r(x, y) -> r(y, x),
    transR forall[x, y, z A]() r(x, y) -> r(y, z) -> r(x, z),
    a, b, c, d A,
    hab r(a, b),
    hcb r(c, b),
    hcd r(c, d),
) r(a, d) {
    exact transR(transR(hab, symmR(hcb)), hcd)
}
```

To get used to using universal quantifiers, you should try some of the exercises at the end of this chapter.

It is the typing rule for dependent function types, and the universal quantifier in particular, that distinguishes `Prop` from other types. Suppose `A` is in `Sort(i)` and `B` is in `Sort(j)`, where the expression `B` may depend on a variable `x` of type `A`. Then `func(x A) B` is an element of `Sort(imax(i, j))`, where `imax(i, j)` is the maximum of `i` and `j` if `j` is not `0`, and `0` otherwise.

The idea is as follows. If `j` is not `0`, the type of dependent functions from `A` to `B` "lives" in the universe whose index is the maximum of `i` and `j`. Suppose, however, that `B` is in `Sort(0)`, that is, a proposition. In that case, `forall(x A) B` is a proposition as well, no matter which universe `A` lives in. This reflects the interpretation of `Prop` as the type of propositions rather than data, and it is what makes `Prop` *impredicative*.

The term "predicative" stems from foundational developments around the turn of the twentieth century, when logicians such as Poincaré and Russell blamed set-theoretic paradoxes on the "vicious circles" that arise when we define a property by quantifying over a collection that includes the very property being defined. Notice that if `A` is any type, we can form the type `A -> Prop` of all predicates on `A`. The impredicativity of `Prop` means that we can form propositions that quantify over `A -> Prop`. In particular, we can define predicates on `A` by quantifying over all predicates on `A`, which is exactly the type of circularity that was once considered problematic.

## Equality

Let us now turn to one of the most fundamental relations, equality, written `a == b`. In the chapter on [inductive types](07_inductive_types.md#inductive-types), we will explain *how* equality is defined. In the meanwhile, here we explain how to use it.

A fundamental property of equality is that it is an equivalence relation:

```go
#check Eq.Refl  // Eq.Refl[u Level, A Sort(u), a A]() a == a
#check Eq.Symm  // Eq.Symm[u Level, A Sort(u), a, b A](h a == b) b == a
#check Eq.Trans // Eq.Trans[u Level, A Sort(u), a, b, c A](h1 a == b, h2 b == c) a == c
```

Thus, for example, we can specialize the example from the previous section to the equality relation. `Symm` and `Trans` are methods of the proof of an equation, so there are two ways to call them:

```go
var [A Type, a, b, c, d A]

theorem Chain(hab a == b, hcb c == b, hcd c == d) a == d {
    exact Eq.Trans(Eq.Trans(hab, Eq.Symm(hcb)), hcd)
}

theorem Chain2(hab a == b, hcb c == b, hcd c == d) a == d {
    exact hab.Trans(hcb.Symm()).Trans(hcd)
}
```

Reflexivity is more powerful than it looks. Recall that terms in the Calculus of Constructions have a computational interpretation, and that the logical framework treats terms with a common reduct as the same. As a result, some nontrivial identities can be proved by reflexivity:

```go
var [A, B Type]

theorem Beta(f func(A) B, a A) (func(x A) { f(x) })(a) == f(a) { exact Eq.Refl }

theorem Fst(a A, b B) Prod{a, b}.fst == a { exact Eq.Refl }

theorem TwoPlusThree() 2 + 3 == 5 { exact Eq.Refl }
```

This feature of the framework is so important that there is a tactic for it, `rfl`:

```go
theorem TwoPlusThree() 2 + 3 == 5 { rfl }
```

Equality is much more than an equivalence relation, however. It has the important property that every assertion respects the equivalence, in the sense that we can substitute equal expressions without changing the truth value. That is, given `h1`, a proof of `a == b`, and `h2`, a proof of `p(a)`, we can construct a proof of `p(b)` using substitution, `eq.Subst(h1, h2)`:

```go
import "std/eq"

var [A Type]

theorem Substitution(a, b A, p func(A) Prop, h1 a == b, h2 p(a)) p(b) {
    exact eq.Subst(h1, h2)
}
```

The following rules carry out more explicit substitutions. They deal with terms of the form `s(t)`. `CongrArg` replaces the argument, `CongrFun` replaces the function that is being applied, and `Congr` replaces both at once.

<!-- continue -->
```go
var a, b A
var f, g func(A) Nat

theorem C1(h1 a == b) f(a) == f(b) { exact CongrArg(f, h1) }

theorem C2(h2 f == g) f(a) == g(a) { exact eq.CongrFun(h2, a) }

theorem C3(h1 a == b, h2 f == g) f(a) == g(b) { exact eq.Congr(h2, h1) }
```

The library contains a large number of common identities on the natural numbers. They are methods of `Nat`, so `a.AddComm(b)` and `Nat.AddComm(a, b)` are the same proof:

```go
var a, b, c Nat

theorem N1() a + 0 == a { exact a.AddZero() }

theorem N2() 0 + a == a { exact a.ZeroAdd() }

theorem N3() a * 1 == a { exact a.MulOne() }

theorem N4() 1 * a == a { exact a.OneMul() }

theorem N5() a + b == b + a { exact a.AddComm(b) }

theorem N6() a + b + c == a + (b+c) { exact a.AddAssoc(b, c) }

theorem N7() a * b == b * a { exact a.MulComm(b) }

theorem N8() a * b * c == a * (b*c) { exact a.MulAssoc(b, c) }

theorem N9() a*(b+c) == a*b + a*c { exact a.LeftDistrib(b, c) }

theorem N10() (a + b)*c == a*c + b*c { exact a.RightDistrib(b, c) }
```

Here is an example of a calculation in the natural numbers that uses substitution combined with associativity and distributivity. The substitutions are done by the tactic `rewrite`: given a proof of `s == t`, it replaces `s` by `t`, here in the hypothesis `h1`.

```go
theorem Square(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
    var h1 (x + y)*(x+y) == (x+y)*x + (x+y)*y = (x + y).LeftDistrib(x, y)
    rewrite x.RightDistrib(y, x), x.RightDistrib(y, y) at h1
    exact h1.Trans((x*x + y*x).AddAssoc(x*y, y*y).Symm())
}
```

Notice that the implicit parameter `p` of `eq.Subst`, which provides the context in which the substitution is to occur, has type `A -> Prop`. Inferring this predicate requires an instance of *higher-order unification*. In full generality, the problem of determining whether a higher-order unifier exists is undecidable, and Mathkick can at best provide imperfect and approximate solutions. As a result, `eq.Subst` doesn't always do what you want it to. `rewrite` computes the predicate by looking for the left side of the equation, and often succeeds where applying `eq.Subst` fails.

Because equational reasoning is so common and important, there are a number of mechanisms to carry it out more effectively. The next section offers syntax for calculational proofs. More importantly, equational reasoning is supported by a term rewriter, a simplifier, and other kinds of automation. They are described briefly in the next section, and then in greater detail in the next chapter.

## Calculational Proofs

A calculational proof is just a chain of intermediate results that are meant to be composed by basic principles such as the transitivity of equality. It is written with the tactic `calc`:

<!-- fragment -->
```go
calc {
    expr0 op1 expr1 : proof1
    _ op2 expr2     : proof2
    …
    _ opN exprN     : proofN
}
```

Each step is a relation and its proof, separated by a colon. After the first step, `_` stands for the right side of the previous one. Here is an example:

```go
theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
    calc {
        a == b     : h1
        _ == c + 1 : h2
        _ == d + 1 : CongrArg(Nat.Succ, h3)
        _ == 1 + d : d.AddComm(1)
        _ == e     : h4.Symm()
    }
}
```

This style of writing proofs is most effective when it is used in conjunction with the tactics `simp` and `rewrite`, which are discussed in greater detail in the next chapter. Tactics can be used inside a term as `proof { … }`. For example, the proof above could be written as follows:

```go
theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
    calc {
        a == b     : proof { rewrite h1 }
        _ == c + 1 : proof { rewrite h2 }
        _ == d + 1 : proof { rewrite h3 }
        _ == 1 + d : proof { rewrite Nat.AddComm }
        _ == e     : proof { rewrite h4 }
    }
}
```

Essentially, `rewrite` uses a given equality, which can be a hypothesis, a theorem name, or a complex term, to rewrite the goal. If doing so reduces the goal to an identity `t == t`, the tactic applies reflexivity to prove it.

Rewrites can be applied sequentially, so that the proof above can be shortened to this:

```go
theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
    calc {
        a == d + 1 : proof { rewrite h1, h2, h3 }
        _ == 1 + d : proof { rewrite Nat.AddComm }
        _ == e     : proof { rewrite h4 }
    }
}
```

Or even this:

```go
theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
    rewrite h1, h2, h3, Nat.AddComm, h4
}
```

The tactic `simp`, instead, rewrites the goal by applying the given identities repeatedly, in any order, anywhere they are applicable in a term. It also uses other rules that have been previously declared to the system, and applies commutativity wisely to avoid looping. As a result, we can also prove the theorem as follows:

```go
theorem T(a, b, c, d, e Nat, h1 a == b, h2 b == c + 1, h3 c == d, h4 e == 1 + d) a == e {
    simp h1, h2, h3, h4, Nat.AddComm
}
```

`calc` can combine different relations, as long as they support some form of transitivity:

```go
theorem Lt(a, b, c, d Nat, h1 a == b, h2 b <= c, h3 c + 1 < d) a < d {
    calc {
        a == b     : h1
        _ < b + 1  : b.LtSuccSelf()
        _ <= c + 1 : b.SuccLeSucc(c, h2)
        _ < d      : h3
    }
}
```

You can "teach" `calc` new transitivity theorems by declaring instances of the interface `Trans`. Interfaces and instances are introduced [later](10_type_classes.md#type-classes), but the following small example demonstrates how to extend `calc` to divisibility. A relation without an operator is written as a call, and `_` stands in the place of its first argument.

```go
func Divides(x, y Nat) Prop { exists(k Nat) k * x == y }

theorem DividesTrans(x, y, z Nat, h1 Divides(x, y), h2 Divides(y, z)) Divides(x, z) {
    k1, d1 := h1
    k2, d2 := h2
    exists k1 * k2
    rewrite k1.MulComm(k2), k2.MulAssoc(k1, x), d1, d2
}

theorem DividesMul(x, k Nat) Divides(x, k*x) { exists k }

instance DividesDivides Trans[Nat, Divides, Divides, Divides] {trans: DividesTrans}

theorem DividesDouble(x, y, z Nat, h1 Divides(x, y), h2 y == z) Divides(x, 2*z) {
    calc {
        Divides(x, y)   : h1
        _ == z          : h2
        Divides(_, 2*z) : DividesMul(z, 2)
    }
}
```

With `calc`, we can write the proof of `Square` in the last section in a more natural and perspicuous way:

```go
theorem Square(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
    calc {
        (x + y)*(x+y) == (x+y)*x + (x+y)*y : proof { rewrite Nat.LeftDistrib }
        _ == x*x + y*x + (x+y)*y           : proof { rewrite Nat.RightDistrib }
        _ == x*x + y*x + (x*y+y*y)         : proof { rewrite Nat.RightDistrib }
        _ == x*x + y*x + x*y + y*y         : proof { rewrite <-Nat.AddAssoc }
    }
}
```

Here the left arrow before `Nat.AddAssoc` tells `rewrite` to use the identity in the opposite direction. If brevity is what we are after, `rewrite` can do the job on its own, and so can the tactic `ring`, which proves identities of sums and products:

```go
theorem Square(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y {
    rewrite Nat.LeftDistrib, Nat.RightDistrib, Nat.RightDistrib, <-Nat.AddAssoc
}

theorem Square2(x, y Nat) (x + y)*(x+y) == x*x + y*x + x*y + y*y { ring }
```

## The Existential Quantifier

Finally, consider the existential quantifier, written `exists(x A) p(x)`. It is an abbreviation for a more long-winded expression, `Exists(func(x A) p(x))`.

As you should by now expect, there are both an introduction rule and an elimination rule. The introduction rule is straightforward: to prove `exists(x A) p(x)`, it suffices to provide a suitable term `t` and a proof of `p(t)`. Here are some examples:

```go
theorem Pos() exists(x Nat) x > 0 {
    var h 1 > 0 = Nat.LtSuccSelf(0)
    exact Exists.Intro(1, h)
}

theorem Smaller(x Nat, h x > 0) exists(y Nat) y < x { exact Exists.Intro(0, h) }

theorem Between(x, y, z Nat, hxy x < y, hyz y < z) exists(w Nat) x < w && w < z {
    exact Exists.Intro(y, And{hxy, hyz})
}

#check Exists.Intro // Exists.Intro[u Level, A Sort(u), p A -> Prop](w A, h p(w)) Exists[A, p]
```

We can write `{t, h}` for `Exists.Intro(t, h)`, when the type is clear from the context. And as for `And`, nested braces can be flattened:

```go
theorem Smaller(x Nat, h x > 0) exists(y Nat) y < x { exact {0, h} }

theorem Between(x, y, z Nat, hxy x < y, hyz y < z) exists(w Nat) x < w && w < z {
    exact {y, hxy, hyz}
}
```

Note that `Exists.Intro` has an implicit argument: Mathkick has to infer the predicate `p` in the conclusion `exists(x A) p(x)`. This is not a trivial affair. For example, if `hg` proves `g(0, 0) == 0` and we write `Exists.Intro(0, hg)`, there are many possible values for the predicate `p`, corresponding to the theorems `exists(x Nat) g(x, x) == x`, `exists(x Nat) g(x, 0) == x`, and so on. Mathkick uses the context to infer which one is appropriate. In the following example, the same term proves four different statements:

```go
var [g func(Nat, Nat) Nat]

theorem Gex1(hg g(0, 0) == 0) exists(x Nat) g(x, x) == x { exact {0, hg} }

theorem Gex2(hg g(0, 0) == 0) exists(x Nat) g(x, 0) == x { exact {0, hg} }

theorem Gex3(hg g(0, 0) == 0) exists(x Nat) g(0, 0) == x { exact {0, hg} }

theorem Gex4(hg g(0, 0) == 0) exists(x Nat) g(x, x) == 0 { exact {0, hg} }
```

We can view `Exists.Intro` as an information-hiding operation, since it hides the witness to the body of the assertion. The existential elimination rule performs the opposite operation. It allows us to prove a proposition `q` from `exists(x A) p(x)`, by showing that `q` follows from `p(w)` for an arbitrary value `w`. Roughly speaking, since we know there is an `x` satisfying `p(x)`, we can give it a name, say, `w`. If `q` does not mention `w`, then showing that `q` follows from `p(w)` is tantamount to showing that `q` follows from the existence of any such `x`. Like the elimination of `||`, it is written as a `switch`:

```go
var [A Type, p, q func(A) Prop]

theorem ExistsSwap(h exists(x A) p(x) && q(x)) exists(x A) q(x) && p(x) {
    exact switch h {
    case Intro(w, hw): Exists.Intro(w, And{hw.right, hw.left})
    }
}
```

It may be helpful to compare the two rules: the assertion `exists(x A) p(x)` can be thought of as a big disjunction of the propositions `p(a)`, as `a` ranges over all the elements of `A`.

Notice that an existential proposition is very similar to a sigma type, as described in [Chapter 2](02_dependent_type_theory.md#what-makes-dependent-type-theory-dependent). The difference is that existential propositions are *propositions*, while sigma types are *types*. Otherwise, they are very similar. This is another instance of the Curry-Howard isomorphism.

The `switch` "destructs" the existential assertion into the components `w` and `hw`, which can then be used to prove the proposition. We can decompose the conjunction at the same time:

<!-- continue -->
```go
theorem ExistsSwap2(h exists(x A) p(x) && q(x)) exists(x A) q(x) && p(x) {
    exact switch h {
    case {w, hpw, hqw}: {w, hqw, hpw}
    }
}
```

When there is only one case, a local definition with several names does the same, and is shorter. The tactic `intro`, which takes the hypothesis of an implication, accepts such a pattern too:

<!-- continue -->
```go
theorem ExistsSwap3(h exists(x A) p(x) && q(x)) exists(x A) q(x) && p(x) {
    w, hpw, hqw := h
    exact {w, hqw, hpw}
}

theorem ExistsSwap4() (exists(x A) p(x) && q(x)) -> exists(x A) q(x) && p(x) {
    intro {w, hpw, hqw}
    exact {w, hqw, hpw}
}
```

We will see in [Chapter 8](08_induction_and_recursion.md#induction-and-recursion) that all these variations are instances of a more general pattern-matching construct.

In the following example, we define `IsEven(a)` as `exists(b Nat) a == 2 * b`, and then we show that the sum of two even numbers is an even number.

```go
func IsEven(a Nat) Prop { exists(b Nat) a == 2 * b }

theorem EvenPlusEven(a, b Nat, h1 IsEven(a), h2 IsEven(b)) IsEven(a + b) {
    w1, hw1 := h1
    w2, hw2 := h2
    exists w1 + w2
    calc {
        a + b == 2*w1 + 2*w2 : proof { rewrite hw1, hw2 }
        _ == 2 * (w1+w2)     : proof { rewrite Nat.LeftDistrib }
    }
}
```

The tactic `exists` gives the witness, and leaves the rest to prove. The calculation can be left to `rewrite` alone:

<!-- continue -->
```go
theorem EvenPlusEven2(a, b Nat, h1 IsEven(a), h2 IsEven(b)) IsEven(a + b) {
    w1, hw1 := h1
    w2, hw2 := h2
    exists w1 + w2
    rewrite hw1, hw2, Nat.LeftDistrib
}
```

Just as the constructive "or" is stronger than the classical "or", so, too, is the constructive "exists" stronger than the classical "exists". For example, the following implication requires classical reasoning because, from a constructive standpoint, knowing that it is not the case that every `x` satisfies `!p(x)` is not the same as having a particular `x` that satisfies `p(x)`.

```go
import "std/classical"

var [A Type, p func(A) Prop]

theorem ExistsOfNotAllNot(h !(forall(x A) !p(x))) exists(x A) p(x) {
    exact classical.ByContradiction(
        func(h1 !(exists(x A) p(x))) {
            var h2 forall(x A) !p(x) = func(x A, h3 p(x)) { h1({x, h3}) }
            h(h2)
        },
    )
}
```

What follows are some common identities involving the existential quantifier. We encourage you to prove as many as you can. We also leave it to you to determine which are nonconstructive, and hence require some form of classical reasoning.

```go
var [A Type]
var p, q func(A) Prop
var r Prop

theorem X1() (exists(x A) r) -> r { sorry }

theorem X2(a A) r -> exists(x A) r { sorry }

theorem X3() (exists(x A) p(x) && r) <-> (exists(x A) p(x)) && r { sorry }

theorem X4() (exists(x A) p(x) || q(x)) <-> (exists(x A) p(x)) || (exists(x A) q(x)) { sorry }

theorem X5() (forall(x A) p(x)) <-> !(exists(x A) !p(x)) { sorry }

theorem X6() (exists(x A) p(x)) <-> !(forall(x A) !p(x)) { sorry }

theorem X7() !(exists(x A) p(x)) <-> (forall(x A) !p(x)) { sorry }

theorem X8() !(forall(x A) p(x)) <-> (exists(x A) !p(x)) { sorry }

theorem X9() (forall(x A) p(x) -> r) <-> ((exists(x A) p(x)) -> r) { sorry }

theorem X10(a A) (exists(x A) p(x) -> r) <-> ((forall(x A) p(x)) -> r) { sorry }

theorem X11(a A) (exists(x A) r -> p(x)) <-> (r -> exists(x A) p(x)) { sorry }
```

Notice that the second example and the last two examples require the assumption that there is at least one element `a` of type `A`.

Here are solutions to two of the more difficult ones:

```go
import "std/classical"

var [A Type]
var p, q func(A) Prop
var r Prop

theorem X4() (exists(x A) p(x) || q(x)) <-> (exists(x A) p(x)) || (exists(x A) q(x)) {
    constructor
    {
        intro {a, h}
        exact switch h {
        case Inl(hpa): Or.Inl({a, hpa})
        case Inr(hqa): Or.Inr({a, hqa})
        }
    }
    {
        intro h
        exact switch h {
        case Inl({a, hpa}): {a, Or.Inl(hpa)}
        case Inr({a, hqa}): {a, Or.Inr(hqa)}
        }
    }
}

theorem X10(a A) (exists(x A) p(x) -> r) <-> ((forall(x A) p(x)) -> r) {
    constructor
    {
        intro {b, hb}, h2
        exact hb(h2(b))
    }
    {
        intro h1
        cases classical.Em(forall(x A) p(x)) {
        case Inl(hap): exact {a, func(_) { h1(hap) }}
        case Inr(hnap):
            apply classical.ByContradiction
            intro hnex
            apply hnap
            intro x
            apply classical.ByContradiction
            intro hnp
            exact hnex({x, func(hp) { switch hnp(hp) {} }})
        }
    }
}
```

The tactic `constructor` splits the equivalence into its two directions, and each block in braces proves one of them. As the second proof shows, longer proofs are easier to write with tactics, step by step. That is the subject of the next chapter.

## More on the Proof Language

We have seen that function literals, local definitions, and `switch` make it possible to write formal proofs that mirror the structure of informal mathematical proofs. In this section, we discuss some additional features that are often convenient.

Often proofs move from one fact to the next. Here is an example with a chain of inequalities:

```go
var f func(Nat) Nat

theorem Le03(h forall(x Nat) f(x) <= f(x+1)) f(0) <= f(3) {
    var h1 f(0) <= f(1) = h(0)
    var h2 f(0) <= f(2) = Nat.LeTrans(_, _, _, h1, h(1))
    exact Nat.LeTrans(_, _, _, h2, h(2))
}
```

The numbers that `Nat.LeTrans` takes can be inferred from the proofs, so we leave them out with `_`. A last argument `...` stands for all the arguments that remain. Those that are propositions are proved from the hypotheses:

<!-- continue -->
```go
theorem Le02(h forall(x Nat) f(x) <= f(x+1)) f(0) <= f(2) {
    h1 := h(0)
    h2 := h(1)
    exact Nat.LeTrans(_, f(1), _, ...)
}
```

To let the system find one hypothesis by its type, use the tactic `assumption`, as `proof { assumption }` inside a term. It proves the goal by finding a suitable hypothesis in the context. We will learn more about it in the next chapter.

<!-- continue -->
```go
theorem Le03b(h forall(x Nat) f(x) <= f(x+1)) f(0) <= f(3) {
    var _ f(0) <= f(1) = h(0)
    var _ f(0) <= f(2) = Nat.LeTrans(_, f(1), _, proof { assumption }, h(1))
    exact Nat.LeTrans(_, f(2), _, proof { assumption }, h(2))
}
```

## Exercises

1. Prove these equivalences:

```go
var [A Type]
var p, q func(A) Prop

theorem A1() (forall(x A) p(x) && q(x)) <-> (forall(x A) p(x)) && (forall(x A) q(x)) { sorry }

theorem A2() (forall(x A) p(x) -> q(x)) -> (forall(x A) p(x)) -> (forall(x A) q(x)) { sorry }

theorem A3() (forall(x A) p(x)) || (forall(x A) q(x)) -> forall(x A) p(x) || q(x) { sorry }
```

You should also try to understand why the reverse implication is not derivable in the last example.

2. It is often possible to bring a component of a formula outside a universal quantifier, when it does not depend on the quantified variable. Try proving these (one direction of the second of these requires classical logic):

```go
var [A Type]
var p func(A) Prop
var r Prop

theorem B1(a A) (forall(x A) r) <-> r { sorry }

theorem B2() (forall(x A) p(x) || r) <-> (forall(x A) p(x)) || r { sorry }

theorem B3() (forall(x A) r -> p(x)) <-> (r -> forall(x A) p(x)) { sorry }
```

3. Consider the "barber paradox", that is, the claim that in a certain town there is a (male) barber that shaves all and only the men who do not shave themselves. Prove that this is a contradiction:

```go
theorem Barber(Men Type, barber Men, shaves func(Men, Men) Prop, h forall(x Men) shaves(barber, x) <-> !shaves(x, x)) False {
    sorry
}
```

4. Remember that, without any parameters, an expression of type `Prop` is just an assertion. Fill in the definitions of `Prime` and `FermatPrime` below, and construct each of the given assertions. For example, you can say that there are infinitely many primes by asserting that for every natural number `n`, there is a prime number greater than `n`. Goldbach's weak conjecture states that every odd number greater than 5 is the sum of three primes. Look up the definition of a Fermat prime or any of the other statements, if necessary.

```go
func Even(n Nat) Prop { sorry }

func Prime(n Nat) Prop { sorry }

func InfinitelyManyPrimes() Prop { sorry }

func FermatPrime(n Nat) Prop { sorry }

func InfinitelyManyFermatPrimes() Prop { sorry }

func GoldbachConjecture() Prop { sorry }

func GoldbachWeakConjecture() Prop { sorry }

func FermatLastTheorem() Prop { sorry }
```

5. Prove as many of the identities listed in [The Existential Quantifier](#the-existential-quantifier) as you can.

Solutions are in [examples/tpil/quant](../examples/tpil/quant/exercises.math).
