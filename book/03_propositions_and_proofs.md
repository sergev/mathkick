# Propositions and Proofs

By now, you have seen some ways of defining objects and functions. In this chapter, we begin to explain how to write mathematical assertions and proofs in the language of dependent type theory as well.

## Propositions as Types

One strategy for proving assertions about objects defined in the language of dependent type theory is to layer an assertion language and a proof language on top of the definition language. But there is no reason to multiply languages in this way: dependent type theory is flexible and expressive, and we can represent assertions and proofs in the same general framework.

For example, we could introduce a new type, `Prop`, to represent propositions, and introduce constructors to build new propositions from others.

```go
func Implies(p, q Prop) Prop { p -> q }

#check And     // And[a, b Prop]() Prop
#check Or      // Or[a, b Prop]() Prop
#check Not     // Not(a Prop) Prop
#check Implies // Implies(p, q Prop) Prop

var p, q, r Prop

#check p && q                  // p && q : Prop
#check p && q || r             // p && q || r : Prop
#check Implies(p && q, q && p) // Implies(p && q, q && p) : Prop
```

We could then introduce, for each proposition `p`, another type `Proof[p]`, for the type of proofs of `p`. An *axiom* would be a constant of such a type:

<!-- continue -->
```go
type Proof[p1 Prop] struct {
    pf p1
}

axiom AndCommut() Proof[Implies(p && q, q && p)]

#check AndCommut(p, q) // AndCommut(p, q) : Proof[Implies(p && q, q && p)]
```

In addition to axioms, however, we would also need rules to build new proofs from old ones. For example, in many proof systems for propositional logic, we have the rule of *modus ponens*:

> From a proof of `Implies(p, q)` and a proof of `p`, we obtain a proof of `q`.

We could represent this as follows:

<!-- continue -->
```go
axiom ModusPonens(h Proof[Implies(p, q)], hp Proof[p]) Proof[q]
```

Systems of natural deduction for propositional logic also typically rely on the following rule:

> Suppose that, assuming `p` as a hypothesis, we have a proof of `q`. Then we can "cancel" the hypothesis and obtain a proof of `Implies(p, q)`.

We could render this as follows:

<!-- continue -->
```go
axiom ImpliesIntro(h Proof[p] -> Proof[q]) Proof[Implies(p, q)]
```

This approach would provide us with a reasonable way of building assertions and proofs. Determining that an expression `t` is a correct proof of the assertion `p` would then simply be a matter of checking that `t` has type `Proof[p]`.

Some simplifications are possible, however. To start with, we can avoid writing `Proof` repeatedly by conflating `Proof[p]` with `p` itself. In other words, whenever `p` is a proposition, we can interpret `p` as a type, namely, the type of its proofs. We can then read "`t` has type `p`" as the assertion that `t` is a proof of `p`.

Moreover, once we make this identification, the rules for implication show that we can pass back and forth between `Implies(p, q)` and `p -> q`. In other words, an implication between propositions `p` and `q` corresponds to having a function that takes any element of `p` to an element of `q`. As a result, the connective `Implies` is entirely redundant: we can use the usual function type `p -> q` as our notion of implication.

This is the approach followed in the Calculus of Constructions, and hence in Mathkick as well. The fact that the rules for implication in a proof system for natural deduction correspond exactly to the rules for abstraction and application of functions is an instance of the *Curry-Howard isomorphism*, also known as the *propositions-as-types* paradigm. In fact, the type `Prop` is `Sort(0)`, the very bottom of the type hierarchy described in the last chapter. `Prop` has some special features, but like the other type universes, it is closed under the arrow: if `p` and `q` are propositions, so is `p -> q`.

There are at least two ways of thinking about propositions as types. To some who take a constructive view of logic and mathematics, this is a faithful rendering of what it means to be a proposition: a proposition `p` represents a sort of data type, namely, a specification of the type of data that constitutes a proof. A proof of `p` is then simply an object `t` of the right type.

Those not inclined to this ideology can view it, rather, as a simple coding trick. To each proposition `p` we associate a type that is empty if `p` is false, and has a single element if `p` is true. In the latter case, let us say that the type is *inhabited*. It just so happens that the rules for function application and abstraction can conveniently help us keep track of which elements of `Prop` are inhabited. You can think of the inhabitant of `p` as being the "fact that `p` is true". A proof of `p -> q` uses the fact that `p` is true to obtain the fact that `q` is true.

Indeed, the kernel treats any two proofs of the same proposition as definitionally equal. This is known as *proof irrelevance*, and is consistent with the last interpretation. It means that even though we can treat proofs as ordinary objects in the language of dependent type theory, they carry no information beyond the fact that the proposition is true.

The two ways of thinking about propositions as types differ in a fundamental way. From the constructive point of view, proofs are abstract mathematical objects that are *denoted* by suitable expressions in dependent type theory. In contrast, if we think in terms of the coding trick, then the expressions themselves do not denote anything interesting. Rather, it is the fact that we can write them down and check that they are well-typed that ensures that the proposition in question is true. In other words, the expressions *themselves* are the proofs.

Below, we will slip back and forth between these two ways of talking, at times saying that an expression "constructs" or "returns" a proof of a proposition, and at other times simply saying that it "is" such a proof.

In any case, all that really matters is the bottom line. To formally express a mathematical assertion in the language of dependent type theory, we need to exhibit a term `p` of type `Prop`. To *prove* that assertion, we need to exhibit a term `t` of type `p`. Mathkick's task, as a proof assistant, is to help us to construct such a term, and to verify that it is well-formed and has the correct type.

## Working with Propositions as Types

In the propositions-as-types paradigm, theorems involving only `->` can be proved using function literals and application. The `theorem` keyword introduces a new theorem:

```go
var [p, q Prop]

theorem T1() p -> q -> p {
    exact func(hp p) { func(hq q) { hp } }
}
```

The body of a theorem is a block of *tactics*, commands that build a proof step by step. They are the subject of [Chapter 5](05_tactics.md#tactics). In this chapter and the next, we use mainly one of them: `exact` takes an expression, which is the whole proof. So we can study the proofs themselves first.

Compare this proof to the expression `func(x A) { func(y B) { x } }` of type `A -> B -> A`, where `A` and `B` are data types. This is the function that takes arguments `x` and `y`, and returns `x`. The proof of `T1` has the same form, the only difference being that `p` and `q` are elements of `Prop` rather than `Type`. Intuitively, our proof of `p -> q -> p` assumes that `p` and `q` are true, and uses the first hypothesis (trivially) to establish that the conclusion, `p`, is true.

A `theorem` is really a version of `func`: under the propositions-as-types correspondence, proving the theorem `p -> q -> p` is the same as defining an element of the associated type. To the kernel, there is little difference between the two. There are a few pragmatic differences, however. It is normally not necessary to unfold the "definition" of a theorem: by proof irrelevance, any two proofs of it are definitionally equal. Once the proof of a theorem is complete, we only need to know that the proof exists. So a theorem does not unfold, and a declaration whose type is a proposition must be a `theorem`, not a `func`.

The parameters `hp` and `hq` can be viewed as temporary assumptions in the proof of `T1`. We can state the type of the final term `hp` explicitly, with a conversion:

```go
var [p, q Prop]

theorem T1() p -> q -> p {
    exact func(hp p, hq q) { p(hp) }
}
```

Adding such extra information can improve the clarity of a proof, and help detect errors when writing it. It does nothing more than annotate the type; the proof is the same.

As with ordinary definitions, we can move the assumptions to the parameters of the theorem. Then the theorem can be used just like a function:

```go
var [p, q Prop]

theorem T1(hp p, hq q) p { exact hp }

axiom Hp[s Prop]() s

theorem T2() q -> p { exact T1(Hp) }
```

The `axiom` declaration postulates the existence of an element of the given type. It may compromise logical consistency: the axiom `Hp` above says that every proposition is true. With it, we can prove anything:

<!-- continue -->
```go
theorem Unsound() 1 == 0 { exact Hp }

#axioms Unsound // Unsound depends on axioms: Hp
```

The directive `#axioms` tells which axioms a theorem depends on. Declaring an axiom `hp` of type `p` is tantamount to declaring that `p` is true, as witnessed by `hp`. Applying the theorem `T1` to the fact `hp` that `p` is true yields the theorem `T1(hp)`, which states `q -> p`.

The full type of `T1` is a statement about every pair of propositions `p` and `q`. When we make the propositions explicit parameters, we can apply `T1` to different pairs of propositions, to obtain different instances of the general theorem:

```go
theorem T1(p, q Prop, hp p, hq q) p { exact hp }

var p, q, r, s Prop

#check T1(p, q)           // T1(p, q) : p -> q -> p
#check T1(r, s)           // T1(r, s) : r -> s -> r
#check T1(r -> s, s -> r) // T1(r -> s, s -> r) : (r -> s) -> (s -> r) -> r -> s

var h r -> s

#check T1(r -> s, s -> r, h) // T1(r -> s, s -> r, h) : (s -> r) -> r -> s
```

Once again, using the propositions-as-types correspondence, the variable `h` of type `r -> s` can be viewed as the hypothesis, or premise, that `r -> s` holds.

As another example, let us consider the composition function discussed in the last chapter, now with propositions instead of types.

```go
var [p, q, r Prop]

theorem T2(h1 q -> r, h2 p -> q) p -> r {
    exact func(h3 p) { h1(h2(h3)) }
}
```

As a theorem of propositional logic, what does `T2` say?

## Propositional Logic

Mathkick defines all the standard logical connectives. They are Go's Boolean operators, and two arrows:

| Notation | Unicode | Definition | Meaning |
|:---|:---|:---|:---|
| `True` | | `True` | the true proposition |
| `False` | | `False` | the false proposition |
| `!p` | `¬p` | `Not(p)` | not `p` |
| `p && q` | `p ∧ q` | `And[p, q]` | `p` and `q` |
| `p \|\| q` | `p ∨ q` | `Or[p, q]` | `p` or `q` |
| `p -> q` | `p → q` | `func(_ p) q` | if `p`, then `q` |
| `p <-> q` | `p ↔ q` | `Iff[p, q]` | `p` if and only if `q` |

You may type the Unicode symbols; `mkick fmt` replaces them by the operators. They all take values in `Prop`.

```go
var p, q Prop

#check p -> q -> p && q  // p -> q -> p && q : Prop
#check !p -> p <-> False // !p -> p <-> False : Prop
#check p || q -> q || p  // p || q -> q || p : Prop
```

The order of operations is as follows: negation `!` binds most strongly, then `&&`, then `||`, then `->`, and finally `<->`. For example, `a && b -> c || d && e` means `(a && b) -> (c || (d && e))`. Remember that `->` associates to the right, as do `&&` and `||`. So `p -> q -> r` reads "if `p`, then if `q`, then `r`". This is just the "curried" form of `p && q -> r`.

These operators always build propositions, and never compute a `Bool`. For that, there are the functions `and`, `or`, and `not`.

In the last chapter we observed that a function literal can be viewed as an "introduction rule" for `->`: it shows how to introduce, or establish, an implication. Application can be viewed as an "elimination rule", showing how to use an implication in a proof. Each of the other connectives comes with its introduction and elimination rules, too.

### Conjunction

The expression `And{h1, h2}` builds a proof of `p && q` from proofs `h1` of `p` and `h2` of `q`. It is known as the *and-introduction* rule.

```go
var [p, q Prop]

theorem AndIntro(hp p, hq q) p && q { exact And{hp, hq} }
```

The expression `h.left` creates a proof of `p` from a proof `h` of `p && q`. Similarly, `h.right` is a proof of `q`. They are known as the left and right *and-elimination* rules.

<!-- continue -->
```go
theorem AndLeft(h p && q) p { exact h.left }

theorem AndRight(h p && q) q { exact h.right }
```

We can now prove `p && q -> q && p` with the following proof term:

<!-- continue -->
```go
theorem AndSwap(h p && q) q && p { exact And{h.right, h.left} }
```

And-introduction and and-elimination are similar to building a pair and taking its components. The similarity between `p && q` and `Prod[A, B]` is another instance of the Curry-Howard isomorphism, but in contrast to implication and the function type, they are treated separately: `Prod` cannot be used with propositions, and `And` cannot be used with types in `Type`. With the analogy, the proof we have just constructed is similar to a function that swaps the elements of a pair.

We will see in [Chapter 9](09_structures.md#structures-and-records) that `And` and `Prod` are *structures*: such a type has a single canonical *constructor*, which builds an element of the type from a sequence of arguments. When the type is known from the context, its name can be left out:

<!-- continue -->
```go
theorem AndSwap2(h p && q) q && p { exact {h.right, h.left} }
```

There is a fine line between brevity and obfuscation, and omitting information in this way can sometimes make a proof harder to read. But for straightforward constructions like the one above, the notation is clean and effective.

It is common to iterate constructions like `And`. Nested constructors that associate to the right can be flattened, so that these two proofs are equivalent:

<!-- continue -->
```go
theorem Nested(h p && q) q && p && q { exact {h.right, {h.left, h.right}} }

theorem Flat(h p && q) q && p && q { exact {h.right, h.left, h.right} }
```

### Disjunction

The expression `Or.Inl(hp)` creates a proof of `p || q` from a proof `hp` of `p`. Similarly, `Or.Inr(hq)` creates a proof of `p || q` from a proof `hq` of `q`. These are the left and right *or-introduction* rules.

```go
var [p, q Prop]

theorem OrLeft(hp p) p || q { exact Or.Inl(hp) }

theorem OrRight(hq q) p || q { exact Or.Inr(hq) }
```

The *or-elimination* rule is slightly more complicated. The idea is that we can prove `r` from `p || q`, by showing that `r` follows from `p` and that `r` follows from `q`. In other words, it is a proof by cases. It is written as a `switch` on the proof of `p || q`, with one case for each way it can be built. In the following example, we use it to prove `q || p` from `p || q`.

<!-- continue -->
```go
theorem OrSwap(h p || q) q || p {
    exact switch h {
    case Inl(hp): Or.Inr(hp)
    case Inr(hq): Or.Inl(hq)
    }
}
```

In the first case, `h` was built from a proof of `p`, which gets the name `hp`, and in the second from a proof `hq` of `q`. A `switch` is an expression, and each case gives its value. We will see much more of `switch` in [Chapter 8](08_induction_and_recursion.md#pattern-matching).

### Negation and Falsity

Negation, `!p`, is actually defined to be `p -> False`, so we prove `!p` by deriving a contradiction from `p`. Similarly, if `hnp` is a proof of `!p` and `hp` a proof of `p`, the expression `hnp(hp)` is a proof of `False`. The next example uses both these rules:

```go
var [p, q, r Prop]

theorem ModusTollens(hpq p -> q, hnq !q) !p {
    exact func(hp p) { hnq(hpq(hp)) }
}
```

The connective `False` has a single elimination rule, which expresses the fact that anything follows from a contradiction. This rule is sometimes called *ex falso* (short for *ex falso sequitur quodlibet*), or the *principle of explosion*. There is no way to build a proof of `False`, so a `switch` on one has no cases, and it proves anything:

<!-- continue -->
```go
theorem Absurd(hp p, hnp !p) q { exact switch hnp(hp) {} }
```

The arbitrary fact `q` that follows is an implicit argument of `Absurd`, and is inferred automatically. This pattern, deriving an arbitrary fact from contradictory hypotheses, is quite common. Here, for example, is a proof of `r` from `!p`, `q`, and `q -> p`:

<!-- continue -->
```go
theorem UseAbsurd(hnp !p, hq q, hqp q -> p) r { exact Absurd(hqp(hq), hnp) }
```

Incidentally, just as `False` has only an elimination rule, `True` has only an introduction rule, `True.Intro`. In other words, `True` is simply true, and has a canonical proof.

### Logical Equivalence

The expression `Iff{h1, h2}` produces a proof of `p <-> q` from proofs `h1` of `p -> q` and `h2` of `q -> p`. If `h` is a proof of `p <-> q`, then `h.mp` is a proof of `p -> q`, and `h.mpr` is a proof of `q -> p`. The names stand for "modus ponens" and "modus ponens reverse". Here is a proof of `p && q <-> q && p`:

```go
var [p, q Prop]

theorem AndSwap() p && q <-> q && p {
    exact Iff{
        func(h p && q) { And{h.right, h.left} },
        func(h q && p) { And{h.right, h.left} },
    }
}

#check AndSwap[p, q] // AndSwap : p && q <-> q && p

theorem UseAndSwap(h p && q) q && p { exact AndSwap.mp(h) }
```

Here too, the names `Iff` and `And`, and the types of the parameters, may be left out: `{func(h) { {h.right, h.left} }, func(h) { {h.right, h.left} }}` proves `AndSwap` as well.

## Introducing Auxiliary Subgoals

Long proofs are easier to write and to read in steps. A local definition introduces an auxiliary fact in a proof:

```go
var [p, q Prop]

theorem AndSwap(h p && q) q && p {
    hp := h.left
    hq := h.right
    exact {hq, hp}
}
```

The type of the fact can be stated as well, and that often makes a proof clearer:

<!-- continue -->
```go
theorem AndSwap2(h p && q) q && p {
    var hp p = h.left
    var hq q = h.right
    exact {hq, hp}
}
```

This simple device is extremely useful when it comes to structuring long proofs, since we can use intermediate facts as stepping stones leading to the final goal. In a term, a block can hold local definitions too:

<!-- continue -->
```go
theorem AndSwap3() p && q -> q && p {
    exact func(h) {
        hp := h.left
        hq := h.right
        {hq, hp}
    }
}
```

There is also a structured way of reasoning backwards from a goal, which models the "it suffices to show" construction in ordinary mathematics:

<!-- continue -->
```go
theorem AndSwap4(h p && q) q && p {
    hp := h.left
    apply func(hq q) { And{hq, hp} }
    show q
    exact h.right
}
```

The tactic `apply` takes a proof of `q -> q && p`, that is, a proof that it indeed suffices to show `q`. What remains is to prove `q`. The tactic `show` just states what is left to prove, for the reader.

## Classical Logic

The introduction and elimination rules we have seen so far are all constructive, which is to say, they reflect a computational understanding of the logical connectives based on the propositions-as-types correspondence. Ordinary classical logic adds to this the law of the excluded middle, `p || !p`. To use this principle, import the package `std/classical`:

```go
import "std/classical"

#check classical.Em // classical.Em(q Prop) q || !q
```

Intuitively, the constructive "or" is very strong: asserting `p || q` amounts to knowing which is the case. If `RH` represents the Riemann hypothesis, a classical mathematician is willing to assert `RH || !RH`, even though we cannot yet assert either disjunct.

One consequence of the law of the excluded middle is the principle of double-negation elimination:

<!-- continue -->
```go
var [p, q Prop]

theorem Dne(h !!p) p {
    exact switch classical.Em(p) {
    case Inl(hp):  hp
    case Inr(hnp): switch h(hnp) {}
    }
}
```

Double-negation elimination allows one to prove any proposition `p` by assuming `!p` and deriving `False`, because that amounts to proving `!!p`. In other words, it allows one to carry out a proof by contradiction, something which is not generally possible in constructive logic. As an exercise, you might try proving the converse, that is, showing that `Em` can be proved from `Dne`.

The package also has the proof by contradiction as a theorem, `ByContradiction`:

<!-- continue -->
```go
theorem Dne2(h !!p) p {
    exact classical.ByContradiction(func(h1 !p) { h(h1) })
}
```

If you are not used to thinking constructively, it may take some time for you to get a sense of where classical reasoning is used. It is needed in the following example because, from a constructive standpoint, knowing that `p` and `q` are not both true does not necessarily tell you which one is false:

<!-- continue -->
```go
theorem NotAnd(h !(p && q)) !p || !q {
    exact switch classical.Em(p) {
    case Inl(hp):  Or.Inr(func(hq q) { h({hp, hq}) })
    case Inr(hnp): Or.Inl(hnp)
    }
}
```

We will see later that there *are* situations in constructive logic where principles like excluded middle and double-negation elimination are permissible, and Mathkick supports the use of classical reasoning in such contexts without relying on the axioms: see [Decidable Propositions](10_type_classes.md#decidable-propositions). The axioms behind excluded middle are discussed in [Chapter 11](11_axioms_and_computation.md#axioms-and-computation).

## Examples of Propositional Validities

The standard library contains proofs of many valid statements of propositional logic, in the package `std/logic`, all of which you are free to use in proofs of your own. The following list includes a number of common identities.

Commutativity:

1. `p && q <-> q && p`
2. `p || q <-> q || p`

Associativity:

3. `(p && q) && r <-> p && (q && r)`
4. `(p || q) || r <-> p || (q || r)`

Distributivity:

5. `p && (q || r) <-> (p && q) || (p && r)`
6. `p || (q && r) <-> (p || q) && (p || r)`

Other properties:

7. `(p -> (q -> r)) <-> (p && q -> r)`
8. `((p || q) -> r) <-> (p -> r) && (q -> r)`
9. `!(p || q) <-> !p && !q`
10. `!p || !q -> !(p && q)`
11. `!(p && !p)`
12. `p && !q -> !(p -> q)`
13. `!p -> (p -> q)`
14. `(!p || q) -> (p -> q)`
15. `p || False <-> p`
16. `p && False <-> False`
17. `!(p <-> !p)`
18. `(p -> q) -> (!q -> !p)`

These require classical reasoning:

19. `(p -> q || r) -> ((p -> q) || (p -> r))`
20. `!(p && q) -> !p || !q`
21. `!(p -> q) -> p && !q`
22. `(p -> q) -> (!p || q)`
23. `(!q -> !p) -> (p -> q)`
24. `p || !p`
25. `(((p -> q) -> p) -> p)`

The keyword `sorry` magically produces a proof of anything, or an object of any data type at all. Of course, it is unsound as a proof method, and Mathkick warns about each declaration that uses it. But it is very useful for building long proofs incrementally. Start writing the proof from the top down, using `sorry` to fill in subproofs. Make sure Mathkick accepts the term with all the `sorry`s; if not, there are errors that you need to correct. Then go back and replace each `sorry` with an actual proof, until no more remain.

<!-- errors -->
```go
theorem AndSwap(p, q Prop, h p && q) q && p { exact {sorry, h.left} } // WARNING "sorry"
```

Here is another useful trick. Instead of `sorry`, you can use an underscore `_` as a placeholder. Recall that this asks Mathkick to fill in the argument automatically. If it fails to do so, the error shows the type of the term that is missing. You can then construct a proof by incrementally filling in these placeholders.

<!-- errors -->
```go
theorem AndSwap(p, q Prop, h p && q) q && p { exact {_, h.left} } // ERROR "cannot infer"
```

For reference, here are two sample proofs of validities taken from the list above.

```go
import "std/classical"

var [p, q, r Prop]

// Distributivity.
theorem Distrib() p && (q || r) <-> (p && q) || (p && r) {
    exact Iff{
        func(h p && (q || r)) {
            hp := h.left
            switch h.right {
            case Inl(hq): Or.Inl(And{hp, hq})
            case Inr(hr): Or.Inr(And{hp, hr})
            }
        },
        func(h p && q || p && r) {
            switch h {
            case Inl(hpq): And{hpq.left, Or.Inl(hpq.right)}
            case Inr(hpr): And{hpr.left, Or.Inr(hpr.right)}
            }
        },
    }
}

// An example that requires classical reasoning.
theorem NotAndNot(h !(p && !q)) p -> q {
    exact func(hp p) {
        switch classical.Em(q) {
        case Inl(hq):  hq
        case Inr(hnq): switch h({hp, hnq}) {}
        }
    }
}
```

## Exercises

1. Prove the following identities, replacing the `sorry` placeholders with actual proofs.

```go
var [p, q, r Prop]

// Commutativity of && and ||.
theorem E1() p && q <-> q && p { sorry }

theorem E2() p || q <-> q || p { sorry }

// Associativity of && and ||.
theorem E3() (p && q) && r <-> p && (q && r) { sorry }

theorem E4() (p || q) || r <-> p || (q || r) { sorry }

// Distributivity.
theorem E5() p && (q || r) <-> (p && q) || (p && r) { sorry }

theorem E6() p || (q && r) <-> (p || q) && (p || r) { sorry }

// Other properties.
theorem E7() (p -> (q -> r)) <-> (p && q -> r) { sorry }

theorem E8() ((p || q) -> r) <-> (p -> r) && (q -> r) { sorry }

theorem E9() !(p || q) <-> !p && !q { sorry }

theorem E10() !p || !q -> !(p && q) { sorry }

theorem E11() !(p && !p) { sorry }

theorem E12() p && !q -> !(p -> q) { sorry }

theorem E13() !p -> (p -> q) { sorry }

theorem E14() (!p || q) -> (p -> q) { sorry }

theorem E15() p || False <-> p { sorry }

theorem E16() p && False <-> False { sorry }

theorem E17() (p -> q) -> (!q -> !p) { sorry }
```

2. Prove the following identities. These require classical reasoning, so import `std/classical`.

```go
var [p, q, r Prop]

theorem C1() (p -> q || r) -> ((p -> q) || (p -> r)) { sorry }

theorem C2() !(p && q) -> !p || !q { sorry }

theorem C3() !(p -> q) -> p && !q { sorry }

theorem C4() (p -> q) -> (!p || q) { sorry }

theorem C5() (!q -> !p) -> (p -> q) { sorry }

theorem C6() p || !p { sorry }

theorem C7() (((p -> q) -> p) -> p) { sorry }
```

3. Prove `!(p <-> !p)` without using classical logic.

Solutions, written with tactics, are in [examples/tpil/props](../examples/tpil/props/exercises.math).
