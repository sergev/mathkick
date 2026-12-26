# Tactics

In this chapter, we describe an alternative approach to constructing proofs, using *tactics*. A proof term is a representation of a mathematical proof; tactics are commands, or instructions, that describe how to build such a proof. Informally, you might begin a mathematical proof by saying "to prove the forward direction, unfold the definition, apply the previous lemma, and simplify". Just as these are instructions that tell the reader how to find the relevant proof, tactics are instructions that tell Mathkick how to construct a proof term. They naturally support an incremental style of writing proofs, in which you decompose a proof and work on goals one step at a time.

We will describe proofs that consist of sequences of tactics as "tactic-style" proofs, to contrast with the proof terms we have seen so far, which we will call "term-style" proofs. Each style has its own advantages and disadvantages. Tactic-style proofs can be harder to read, because they require the reader to predict or guess the results of each instruction. But they can also be shorter and easier to write. Moreover, tactics offer a gateway to automation, since automated procedures are themselves tactics.

## Entering Tactic Mode

Stating a theorem creates a *goal*, namely, the goal of constructing a term with the expected type. For example, the following creates the goal of constructing a term of type `p && q && p`, in a context with propositions `p` and `q`, and proofs `hp` of `p` and `hq` of `q`:

```go
theorem Test(p, q Prop, hp p, hq q) p && q && p {
    sorry
}
```

Mathkick displays this goal as follows, with one variable or hypothesis per line, and then the *target* after `|-`:

```
p Prop
q Prop
hp p
hq q
|- p && q && p
```

The body of a theorem is a sequence of tactics, separated by line breaks or semicolons, which has to meet the goal:

```go
theorem Test(p, q Prop, hp p, hq q) p && q && p {
    apply And.Mk
    exact hp
    apply And.Mk
    exact hq
    exact hp
}
```

The tactic `apply` applies an expression, viewed as denoting a function with zero or more arguments. It unifies the conclusion with the target of the current goal, and creates new goals for the remaining arguments. `And.Mk` is the constructor of `And`, the function behind `And{…}`. In the example above, `apply And.Mk` yields two goals:

```
goal 1 of 2:
p Prop
q Prop
hp p
hq q
|- p
goal 2 of 2:
p Prop
q Prop
hp p
hq q
|- q && p
```

Tactics work on the first goal. It is met with the command `exact hp`. The tactic `exact` is just a variant of `apply` which signals that the expression given should fill the goal exactly. It is good form to use it, since its failure signals that something has gone wrong. It is also more robust than `apply`, since the elaborator takes the expected type into account when processing the expression.

You can write a tactic proof incrementally. In VS Code, a panel shows the current goal whenever the cursor is in a tactic block. Elsewhere, `mkick prove` reports an incomplete proof as an error, `unsolved goals`, and lists the goals that remain. The tactic `trace` prints the goals at any point of a proof, and changes nothing. If a tactic fails, the error shows the goals at that point.

Tactics can take compound expressions, not just single identifiers. The following is a shorter version of the preceding proof. Two tactics on one line are separated by a semicolon:

```go
theorem Test(p, q Prop, hp p, hq q) p && q && p {
    apply And.Mk(hp); exact And{hq, hp}
}
```

A block in braces *focuses* on the first goal, and hides the others. It is an error if the goal is not fully solved at the end of the block. When a tactic leaves several goals, use one block for each, to show the structure of the proof:

```go
theorem Test(p, q Prop, hp p, hq q) p && q && p {
    apply And.Mk
    { exact hp }
    {
        apply And.Mk
        { exact hq }
        { exact hp }
    }
}
```

Wherever a term is expected, `proof { … }` enters tactic mode. So the two styles can be mixed freely:

```go
theorem Test(p, q Prop, hp p, hq q) p && q && p {
    exact {hp, proof { apply And.Mk; exact hq; exact hp }}
}
```

## Basic Tactics

In addition to `apply` and `exact`, another useful tactic is `intro`, which introduces a hypothesis. What follows is an example of an identity from propositional logic that we proved in a previous chapter, now proved using tactics.

```go
theorem Distrib(p, q, r Prop) p && (q || r) <-> (p && q) || (p && r) {
    apply Iff.Mk
    {
        intro h
        cases h.right {
        case Inl(hq):
            apply Or.Inl
            apply And.Mk
            { exact h.left }
            { exact hq }
        case Inr(hr):
            apply Or.Inr
            apply And.Mk
            { exact h.left }
            { exact hr }
        }
    }
    {
        intro h
        cases h {
        case Inl(hpq):
            apply And.Mk
            { exact hpq.left }
            { apply Or.Inl; exact hpq.right }
        case Inr(hpr):
            apply And.Mk
            { exact hpr.left }
            { apply Or.Inr; exact hpr.right }
        }
    }
}
```

The tactic `cases` is the counterpart of `switch` in tactic mode. It is described [below](#more-tactics).

`intro` can more generally be used to introduce a variable of any type, and several variables at once:

```go
func Ident(A Type) A -> A {
    proof {
        intro a
        exact a
    }
}

theorem Reflexive(A Type) forall(x A) x == x {
    intro x
    exact Eq.Refl
}

theorem Several() forall(a, b, c Nat) a == b -> a == c -> c == b {
    intro a, b, c, h1, h2
    exact h2.Symm().Trans(h1)
}
```

As the tactic `apply` is a command for constructing function applications interactively, the tactic `intro` is a command for constructing function literals interactively. As in a local definition, a pattern takes a value apart as it is introduced:

```go
theorem ExistsSwap[A Type](p, q func(A) Prop) (exists(x A) p(x) && q(x)) -> exists(x A) q(x) && p(x) {
    intro {w, hpw, hqw}
    exact {w, hqw, hpw}
}
```

`intro` can be used without any arguments, in which case it introduces as many variables as it can, with their names in the target. A hypothesis without a name is called `x`, and a name that is taken gets a prime.

The tactic `assumption` looks through the assumptions in the context of the current goal, and if there is one matching the target, it applies it.

```go
var x, y, z, w Nat

theorem ByAssumption(h1 x == y, h2 y == z, h3 z == w) x == w {
    apply h1.Trans
    apply h2.Trans
    assumption // applies h3
}
```

It will fill in unknown parts of the target if necessary. In the next proof, `apply Eq.Trans` does not know the middle term of the chain, and `assumption` determines it:

<!-- continue -->
```go
theorem ByAssumption2(h1 x == y, h2 y == z, h3 z == w) x == w {
    apply Eq.Trans
    assumption // solves x == ?b with h1
    apply Eq.Trans
    assumption // solves y == ?b with h2
    assumption // solves z == w with h3
}
```

The tactic `rfl` solves goals that are equations, or equivalences, between definitionally equal terms:

```go
theorem Beta(y Nat) (func(x Nat) { 0 })(y) == 0 { rfl }
```

Another tactic that is sometimes useful is `revert`, which is, in a sense, an inverse to `intro`:

```go
theorem Rev(x Nat) x == x {
    revert x
    intro y
    rfl
}

theorem RevHyp(x, y Nat, h x == y) y == x {
    revert h
    intro h1
    exact h1.Symm()
}
```

After `revert h`, the hypothesis has moved into the target, as an implication:

```
x Nat
y Nat
|- x == y -> y == x
```

But `revert` is even more clever, in that it will revert not only an element of the context but also all the elements that depend on it. Reverting `x` in the example above brings `h` along with it. (In goals, `forall` is displayed as `func`; they mean the same.)

```
y Nat
|- func(x Nat) x == y -> y == x
```

You can also revert several elements at once, as `revert x, y`.

You can only revert an element of the context, that is, a local variable or hypothesis. But you can replace an arbitrary expression in the target by a fresh variable using the tactic `generalize`:

```go
theorem Gen() 3 == 3 {
    generalize 3 == x
    revert x
    intro y
    rfl
}
```

After `generalize`, the goal is

```
x Nat
|- x == x
```

Be careful: not every generalization preserves the validity of the goal. Here, `generalize` replaces a goal that could be proved using `rfl` with one that is not provable:

```go
theorem Gen2() 2 + 3 == 5 {
    generalize 3 == x
    sorry // 2 + x == 5
}
```

In this example, the tactic `sorry` is the analogue of the proof term `sorry`. It closes the current goal, producing the usual warning. To preserve the validity of the goal, `generalize` can record the fact that `3` has been replaced by `x`, as a hypothesis with the name after `as`:

```go
theorem Gen3() 2 + 3 == 5 {
    generalize 3 == x as h
    rewrite <-h
}
```

Following `generalize`, `h` is a proof that `3 == x`:

```
x Nat
h 3 == x
|- 2 + x == 5
```

Here the tactic `rewrite` uses `h` to replace `x` by `3` again. It is discussed [below](#rewriting).

## More Tactics

Some additional tactics are useful for constructing and destructing propositions and data. For a target of the form `p || q`, the tactics `left` and `right` stand for `apply Or.Inl` and `apply Or.Inr`. Conversely, the tactic `cases` can be used to decompose a disjunction:

```go
var [p, q, r Prop]

theorem OrSwap() p || q -> q || p {
    intro h
    cases h {
    case Inl(hp): right; exact hp
    case Inr(hq): left; exact hq
    }
}
```

Note that the syntax is that of `switch`. The cases can be given in any order, and each of them must solve its goal. You can also use `cases` without a block. Then it leaves one goal for each alternative, in the order of the constructors:

<!-- continue -->
```go
theorem OrSwap2() p || q -> q || p {
    intro h
    cases h
    { right; assumption }
    { left; assumption }
}
```

This is particularly useful when you can close several goals using the same tactic. The block after `all` is run on every goal:

<!-- continue -->
```go
theorem OrSelf() p || p -> p {
    intro h
    cases h
    all { assumption }
}
```

The tactic `cases` can also be used to decompose a conjunction:

<!-- continue -->
```go
theorem AndSwap() p && q -> q && p {
    intro h
    cases h {
    case Mk(hp, hq): constructor; exact hq; exact hp
    }
}
```

In this example, there is only one goal after `cases`, with `h` replaced by a pair of assumptions:

```
p Prop
q Prop
hp p
hq q
|- q && p
```

The tactic `constructor` applies the unique constructor for conjunction, `And.Mk`. When there is only one case, a local definition, as `hp, hq := h`, is shorter than `cases`. With these tactics, an example from the previous section can be rewritten as follows:

<!-- continue -->
```go
theorem Distrib() p && (q || r) <-> (p && q) || (p && r) {
    constructor
    {
        intro {hp, hqr}
        cases hqr
        { left; constructor; all { assumption } }
        { right; constructor; all { assumption } }
    }
    {
        intro h
        cases h {
        case Inl(hpq): hp, hq := hpq; constructor; exact hp; left; exact hq
        case Inr(hpr): hp, hr := hpr; constructor; exact hp; right; exact hr
        }
    }
}
```

You will see in [Chapter 7](07_inductive_types.md#inductive-types) that these tactics are quite general. The tactic `cases` can be used to decompose any element of an inductively defined type, and `constructor` applies the first applicable constructor of an inductively defined type. For example, you can use `cases` with an existential quantifier, and the tactic `exists` to give a witness:

```go
var [p, q func(Nat) Prop]

theorem ExistsOr() (exists(x Nat) p(x)) -> exists(x Nat) p(x) || q(x) {
    intro h
    cases h {
    case Intro(x, px): exists x; left; exact px
    }
}
```

These tactics can be used on data just as well as propositions. In the next example, they are used to define a function which swaps the components of a pair:

```go
func SwapPair[A, B Type](p Prod[A, B]) Prod[B, A] {
    proof {
        cases p
        constructor
        all { assumption }
    }
}
```

Up to the names of the variables, the definition is identical to the proof of the analogous proposition for conjunction. The tactic `cases` will also do a case distinction on a natural number:

```go
theorem NatCases(p func(Nat) Prop, h0 p(0), h1 forall(n Nat) p(n + 1), m Nat) p(m) {
    cases m {
    case Zero:    exact h0
    case Succ(n): exact h1(n)
    }
}
```

`cases`, and its companion, the tactic `induction`, are discussed in greater detail in [Tactics for Inductive Types](07_inductive_types.md#tactics-for-inductive-types).

The tactic `contradiction` searches for a contradiction among the hypotheses of the current goal:

```go
theorem Contra(p, q Prop) p && !p -> q {
    intro {hp, hnp}
    contradiction
}
```

A few more tactics tidy up the context: `clear h` removes a hypothesis, `rename h as h1` renames it, and `specialize h(a)` replaces a hypothesis that is a function by its application to `a`.

## Structuring Tactic Proofs

Tactics often provide an efficient way of building a proof, but long sequences of instructions can obscure the structure of the argument. In this section, we describe some means that make tactic-style proofs more readable and robust.

One thing that is nice about the two styles is that you can pass between them freely. The tactics `apply` and `exact` expect arbitrary terms, and a small term is often clearer than several tactics:

```go
var [p, q, r Prop]

theorem Distrib() p && (q || r) <-> (p && q) || (p && r) {
    constructor
    {
        intro h
        cases h.right {
        case Inl(hq): exact Or.Inl({h.left, hq})
        case Inr(hr): exact Or.Inr({h.left, hr})
        }
    }
    {
        intro h
        cases h {
        case Inl(hpq): exact {hpq.left, Or.Inl(hpq.right)}
        case Inr(hpr): exact {hpr.left, Or.Inr(hpr.right)}
        }
    }
}
```

The tactic `show` declares the target that is about to be solved. That helps the reader, and it can also be used to rewrite a target to something definitionally equal:

```go
theorem ShowSucc(n Nat) n + 1 == Nat.Succ(n) {
    show Nat.Succ(n) == Nat.Succ(n)
    rfl
}
```

A local definition, with or without a type, adds an auxiliary fact to the context, just as in proof terms:

```go
theorem DistribLeft(p, q, r Prop) p && (q || r) -> (p && q) || (p && r) {
    intro {hp, hqr}
    show (p && q) || (p && r)
    cases hqr {
    case Inl(hq):
        var hpq p && q = {hp, hq}
        left
        exact hpq
    case Inr(hr):
        hpr := And{hp, hr}
        right
        exact hpr
    }
}
```

To prove such a fact with tactics, write `proof { … }` as its value. A local definition of data works the same way:

```go
theorem LetTac() exists(x Nat) x + 2 == 8 {
    a := 3 * 2
    exists a
}
```

There is one difference. The value of a definition such as `a` stays visible, so the definition can be unfolded in the rest of the proof. Of a fact, only the type is kept, since by proof irrelevance the proof does not matter.

It is good style to give the proof a structure: every time a tactic leaves more than one goal, enclose the proof of each in a block. Thus if the application of a theorem `Foo` to a goal produces three goals, one would expect the proof to look like this:

<!-- fragment -->
```go
apply Foo
{ /* proof of the first goal */ }
{ /* proof of the second goal */ }
{ /* proof of the final goal */ }
```

## Tactic Combinators

*Tactic combinators* are operations that form new tactics from old ones. They look like Go's statements with blocks. A sequence is already one of them, and `all` is another: the block after `all` is run on every goal.

```go
theorem Both(p, q Prop, hp p, hq q) p && q {
    constructor
    all { assumption }
}
```

This is especially useful when the resulting goals can be finished off in a uniform way.

You will have no doubt noticed by now that tactics can fail. `try { t1 } else { t2 }` runs `t1`, and if it fails, goes back to the state before and runs `t2`:

```go
theorem First(p, q Prop, hp p) p || q {
    try { left; assumption } else { right; assumption }
}

theorem Second(p, q Prop, hq q) p || q {
    try { left; assumption } else { right; assumption }
}
```

In the first example, the first block succeeds, whereas in the second one, it is the second. More alternatives are added with `else try`. Without `else`, `try` always succeeds, though possibly in a trivial way: if its block fails, nothing changes.

`for` repeats a block until it fails or changes nothing. In the next three examples, the same compound tactic succeeds in each case:

```go
var [p, q, r Prop]

theorem Or1(hp p) p || q || r {
    for { try { assumption } else try { left; assumption } else { right } }
}

theorem Or2(hq q) p || q || r {
    for { try { assumption } else try { left; assumption } else { right } }
}

theorem Or3(hr r) p || q || r {
    for { try { assumption } else try { left; assumption } else { right } }
}
```

The tactic tries to solve the goal by assumption; if that fails, it tries the left disjunct; and if that doesn't work, it moves on to the right one.

In a proof, there are often multiple goals outstanding. In the next example, the second `constructor` succeeds on the right conjunct `q && r` but fails on the first, `p`. The `try` ensures that `all` succeeds:

<!-- continue -->
```go
theorem And3(hp p, hq q, hr r) p && q && r {
    constructor
    all { try { constructor } }
    all { assumption }
}
```

With all three combinators, one line proves any nested conjunction of assumptions:

<!-- continue -->
```go
theorem Deep(hp p, hq q, hr r) p && ((p && q) && r) && (q && r && p) {
    for { all { try { constructor } else { assumption } } }
}
```

## Rewriting

The tactics `rewrite` and `simp` were introduced briefly in [Calculational Proofs](04_quantifiers_and_equality.md#calculational-proofs). In this section and the next, we discuss them in greater detail.

`rewrite` provides a basic mechanism for applying substitutions to goals and hypotheses. The most basic form is `rewrite t`, where `t` is a term whose type asserts an equality. For example, `t` can be a hypothesis `h` of type `x == y` in the context; it can be a general lemma, like `Nat.AddComm`, in which case the tactic tries to find suitable values of its parameters; or it can be any compound term asserting a concrete or general equation. In the following example, we use this basic form to rewrite the goal using a hypothesis.

```go
var [k Nat, f func(Nat) Nat]

theorem Rw(h1 f(0) == 0, h2 k == 0) f(k) == 0 {
    rewrite h2 // replace k with 0
    rewrite h1 // replace f(0) with 0
}
```

The first `rewrite` replaces `k` with `0` in the goal `f(k) == 0`. Then, the second one replaces `f(0)` with `0`. The tactic automatically closes any goal of the form `t == t`. Several rewrites can be combined: `rewrite h2, h1` does the same. Here is an example of rewriting using a compound expression:

```go
theorem RwCompound(x, y Nat, p func(Nat) Prop, q Prop, h q -> x == y, h1 p(y), hq q) p(x) {
    rewrite h(hq)
    assumption
}
```

Here, `h(hq)` establishes the equation `x == y`.

By default, `rewrite` uses an equation in the forward direction, matching the left-hand side with an expression, and replacing it with the right-hand side. The notation `<-t` tells the tactic to use the equality `t` in the reverse direction. In this example, `<-h1` instructs the rewriter to replace `b` with `a`:

```go
theorem RwBack(a, b Nat, f func(Nat) Nat, h1 a == b, h2 f(a) == 0) f(b) == 0 {
    rewrite <-h1, h2
}
```

By default, `rewrite` affects only the target. The notation `rewrite t at h` rewrites the hypothesis `h`:

```go
theorem RwAt(f func(Nat) Nat, a Nat, h a + 0 == 0) f(a) == f(0) {
    rewrite Nat.AddZero at h
    rewrite h
}
```

The first step rewrites the hypothesis `a + 0 == 0` to `a == 0`. Then the new hypothesis is used to rewrite the goal to `f(0) == f(0)`.

`rewrite` is not restricted to propositions. In the following example, it rewrites the type of a vector, `Vec(n)` to `Vec(0)`:

```go
import "std/list"

type Vec[n Nat] struct {
    data   List[Nat]
    length data.Length() == n
}

func CastVec(n Nat, h n == 0, t Vec[n]) Vec[0] {
    proof {
        rewrite h at t
        exact t
    }
}
```

### Rewriting at a chosen position

Sometimes the left-hand side of an identity can match more than one subterm, in which case `rewrite` chooses the first match it finds when traversing the term, and then replaces all its occurrences. If that is not the one you want, give the lemma its arguments, to specify the appropriate subterm. Suppose we want to prove `a * (b * c) == a * (c * b)`. With `rewrite Nat.MulComm`, the first match is the whole left side, and the goal becomes `b * c * a == a * (c * b)`. This works:

```go
theorem MulSwap(a, b, c Nat) a * (b*c) == a * (c*b) {
    rewrite Nat.MulComm(b, c)
}
```

`Nat.MulComm(b)` would do as well, since a missing argument may match anything, and so would `Nat.MulComm(_, c)`. Here is a longer example:

```go
theorem AddSwap(a, b, c Nat) a + b + c == a + c + b {
    rewrite Nat.AddAssoc, Nat.AddComm(b), <-Nat.AddAssoc
}
```

The first step rewrites `a + b + c` to `a + (b + c)`. The next step applies commutativity to the term `b + c`; without the argument, the tactic would instead rewrite `a + (b + c)` to `b + c + a`. The last step applies associativity in the reverse direction, rewriting `a + (c + b)` to `a + c + b`.

If a lemma has a hypothesis, pass its proof as an argument:

```go
theorem RwSide(x Nat, g func(Nat, Nat) Nat, h1 forall(x Nat) x != 0 -> g(x, x) == 1, h2 x != 0) g(x, x) + x == 1 + x {
    rewrite h1(x, h2)
}
```

`rewrite` does not work under binders, that is, inside a function literal or a quantifier, when the match mentions the bound variable. For an equation between functions, use the tactic `funext`, which leaves the goal of proving that the values are equal for each argument, or `simp`, which works under binders:

```go
theorem Under() (func(x Nat) { 0 + x }) == (func(x Nat) { x }) {
    funext x
    rewrite Nat.ZeroAdd
}

theorem Under2() (func(x Nat) { 0 + x }) == (func(x Nat) { x }) { simp }
```

## Using the Simplifier

Whereas `rewrite` is designed as a surgical tool for manipulating a goal, the simplifier offers a more powerful form of automation. A number of identities in the library have been tagged with the attribute `@simp`, and the tactic `simp` uses them to iteratively rewrite subterms in an expression.

```go
var x, y, z Nat
var p func(Nat) Prop

theorem Simp1() (x + 0) * (0+y*1+z*0) == x * y { simp }

theorem Simp2(h p(x * y)) p((x + 0) * (0 + y*1 + z*0)) {
    simp
    assumption
}
```

In the first example, the left-hand side of the equality is simplified using the usual identities involving 0 and 1, reducing the goal to `x*y == x*y`. At that point, `simp` applies reflexivity to finish it off. In the second example, `simp` reduces the goal to `p(x * y)`, at which point the assumption `h` finishes it off. Here are some more examples with lists:

```go
import _ "std/list"

theorem Reverse(xs List[Nat]) xs.Append({1, 2, 3}).Reverse() == List[Nat]{3, 2, 1}.Append(xs.Reverse()) {
    simp
}

theorem Length[A Type](xs, ys List[A]) xs.Append(ys).Reverse().Length() == ys.Length() + xs.Length() {
    simp
}
```

As with `rewrite`, you can use the word `at` to simplify a hypothesis. A "wildcard" asterisk stands for all the hypotheses and the target:

```go
var x, y, z Nat
var p func(Nat) Prop

theorem SimpAt(h p((x + 0) * (0 + y*1 + z*0))) p(x * y) {
    simp at h
    assumption
}

theorem SimpAtAll(h1 p(1*x + y), h2 p(x * z * 1)) p(y + 0 + x) && p(x*z) {
    simp at *
    constructor
    all { assumption }
}
```

On the natural numbers and the integers, `simp` puts sums into a normal form: it collects equal terms, and puts the terms in a fixed order. That is why `x + y` and `y + x` have become the same in the last example.

You can also give `simp` the commutativity of an operation as a rule. It may seem that this is problematic, in that repeated application of it causes looping. But the simplifier detects identities that permute their arguments, and uses a technique known as *ordered rewriting*. This means that the system maintains an internal ordering of terms, and only applies the identity if doing so decreases the order.

If an operation `f` is commutative and associative, give `simp` these two facts, together with *left commutativity*, which states `f(x, f(y, z)) == f(y, f(x, z))`. Then two expressions that are equivalent up to associativity and commutativity are rewritten to the same canonical form. The library has the three facts for the multiplication of natural numbers:

```go
theorem Ac(w, x, y, z Nat, p func(Nat) Prop, h p(x * y * z * w)) p(w * (z * (y * x))) {
    simp Nat.MulComm, Nat.MulAssoc, Nat.MulLeftComm
    simp Nat.MulComm, Nat.MulAssoc, Nat.MulLeftComm at h
    exact h
}
```

For numbers, the tactic `ring`, which is described [below](#automation), also proves equations that mix products and sums.

As in this example, you can give `simp` a list of facts to use, including general lemmas, local hypotheses, definitions to unfold, and compound expressions. They are added to the collection of identities that are used to simplify a term.

```go
func f(m, n Nat) Nat { m + n + m }

theorem SimpDef(m, n Nat, h n == 1, h1 0 == m) f(m, n) == n { simp h, h1.Symm(), f }
```

To use all the hypotheses present in the context when simplifying, write `*` in the list:

```go
theorem SimpStar(k Nat, f func(Nat) Nat, h1 f(0) == 0, h2 k == 0) f(k) == 0 { simp * }

theorem SimpStar2(u, w, x, y, z Nat, h1 x == y + z, h2 w == u + x) w == z + y + u { simp * }
```

The simplifier will also do propositional rewriting. For example, using the hypothesis `p`, it rewrites `p && q` to `q` and `p || q` to `True`, which it then proves trivially. Iterating such rewrites produces nontrivial propositional reasoning.

```go
var [p, q, r Prop]

theorem Prop1(hp p) p && q <-> q { simp * }

theorem Prop2(hp p) p || q { simp * }

theorem Prop3(hp p, hq q) p && (q || r) { simp * }
```

In an implication, the simplifier rewrites both sides, and proves a conclusion that is one of the premises:

```go
theorem Premise(y Nat) forall(x Nat) x == 0 -> x + y == y { simp }
```

One thing that makes the simplifier especially useful is that its capabilities can grow as a library develops. For example, suppose we define a list operation that symmetrizes its input by appending its reversal. Then for any list `xs`, `MkSymm(xs).Reverse()` is equal to `MkSymm(xs)`, which can easily be proved by unfolding the definition. We can then use this theorem to prove new results:

```go
import _ "std/list"

func MkSymm[A Type](xs List[A]) List[A] { xs.Append(xs.Reverse()) }

theorem ReverseMkSymm[A Type](xs List[A]) MkSymm(xs).Reverse() == MkSymm(xs) { simp MkSymm }

theorem Use(xs, ys List[Nat]) xs.Append(MkSymm(ys)).Reverse() == MkSymm(ys).Append(xs.Reverse()) {
    simp ReverseMkSymm
}
```

But using `ReverseMkSymm` is generally the right thing to do, and it would be nice if users did not have to invoke it explicitly. You can achieve that by marking it with `@simp`:

```go
import _ "std/list"

func MkSymm[A Type](xs List[A]) List[A] { xs.Append(xs.Reverse()) }

@simp
theorem ReverseMkSymm[A Type](xs List[A]) MkSymm(xs).Reverse() == MkSymm(xs) { simp MkSymm }

theorem Use(xs, ys List[Nat]) xs.Append(MkSymm(ys)).Reverse() == MkSymm(ys).Append(xs.Reverse()) {
    simp
}

theorem UseAt(xs, ys List[Nat], p func(List[Nat]) Prop, h p(xs.Append(MkSymm(ys)).Reverse())) p(MkSymm(ys).Append(xs.Reverse())) {
    simp at h
    assumption
}
```

There is no way to remove the attribute: it holds in the whole package, and in every package that imports it.

By default, `simp` includes all theorems that have been marked with `@simp`. Writing `simp only` excludes these defaults, allowing you to use a more explicitly crafted list of rules. Here, it blocks the use of `ReverseMkSymm`:

<!-- continue -->
```go
theorem Only(xs, ys List[Nat], p func(List[Nat]) Prop, h p(xs.Append(MkSymm(ys)).Reverse())) p(MkSymm(ys).Reverse().Append(xs.Reverse())) {
    simp only List.ReverseAppend at h
    assumption
}
```

A proof with `simp only` does not change its meaning when the library gets new `@simp` theorems. You need not write the list yourself: `simp?` works as `simp`, and prints the call of `simp only` that does the same.

## Splitting on conditions

A goal with an `if` is proved by cases on the condition. The tactic `if` has the syntax of the expression, and adds the condition, or its negation, to the context of each branch. `simp h` then takes the right branch of the `if` in the goal:

```go
func max(a, b Nat) Nat { if a <= b { b } else { a } }

theorem LeMax(a, b Nat) a <= max(a, b) {
    unfold max
    if h := a <= b {
        simp h
    } else {
        simp h
    }
}
```

The tactic `unfold` replaces a name by its definition.

For a function defined by a `switch`, use `cases` on what it switches on. The same tactic often solves all of the goals:

```go
func And2(a, b Bool) Bool {
    switch a, b {
    case true, true: true
    default:         false
    }
}

theorem And2Comm(a, b Bool) And2(a, b) == And2(b, a) {
    cases a
    all { cases b }
    all { rfl }
}
```

## Automation

Several tactics solve a whole class of goals. It is worth trying them before you write a proof by hand.

- **`decide`** evaluates a proposition that has no variables and can be decided by a computation.
- **`omega`** proves goals of linear arithmetic on `Nat` and `Int`: equations and inequalities of sums, with multiplication and division by constants only. It uses the hypotheses.
- **`ring`** proves equations that follow from the laws of `+` and `*`, on `Nat`, `Int`, `Rat`, and any other commutative ring.
- **`linarith`** proves inequalities over an ordered field, such as the rationals, from the hypotheses.
- **`auto`** searches for a proof with the basic tactics of this chapter, the hypotheses, and the lemmas you list.
- **`saturate`** reasons forward: it derives new facts from the hypotheses, with the lemmas you list and those marked `@forward`, until they prove the goal.

```go
import "std/rat"

theorem Decide() 10 * 20 == 200 && 3 < 4 { decide }

theorem Omega(x, y Nat, h x < y) 0 < 1 + x && 2*x + 2 <= 2*y { omega }

theorem Ring(a, b Int) (a + b)*(a-b) == a^2 - b^2 { ring }

theorem Linarith(x, y rat.Rat, h1 x < y, h2 2 * y <= 3) x < 3 / 2 { linarith }

theorem Auto(p, q, r Prop, f p -> q, g q -> r) p -> r && q { auto }
```

Like all tactics, these only build a proof term, which the kernel then checks. How they work is described in [Tactics.md](../doc/Tactics.md).

You cannot define new tactics. But you can extend the ones above: mark lemmas with `@simp`, `@auto`, or `@forward`.

## Exercises

1. Go back to the exercises in [Chapter 3](03_propositions_and_proofs.md#propositions-and-proofs) and [Chapter 4](04_quantifiers_and_equality.md#quantifiers-and-equality) and redo as many as you can now with tactic proofs, using also `rewrite` and `simp` as appropriate.

2. Use tactic combinators to obtain a one-line proof of the following:

```go
theorem OneLine(p, q, r Prop, hp p) (p || q || r) && (q || p || r) && (q || r || p) {
    sorry
}
```

A solution is in [examples/tpil/tactics](../examples/tpil/tactics/tactics.math).
