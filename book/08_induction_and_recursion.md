# Induction and Recursion

In the previous chapter, we saw that inductive definitions provide a powerful means of introducing new types. Moreover, the constructors and the recursors provide the only means of defining functions on these types. By the propositions-as-types correspondence, this means that induction is the fundamental method of proof.

Mathkick provides natural ways of defining recursive functions, performing pattern matching, and writing inductive proofs. You define a function by a `switch` over its arguments, and the function may call itself. You prove a theorem by specifying how to handle the various cases that can arise. Behind the scenes, these descriptions are "compiled" down to primitive recursors. The compiler is not part of the trusted code base; its output consists of terms that are checked independently by the kernel.

## Pattern Matching

We have seen that the `CasesOn` eliminator can be used to define functions and prove theorems by cases, according to the constructors involved in an inductively defined type. But complicated definitions may use several nested `CasesOn` applications, and may be hard to read and understand. Pattern matching provides an approach that is more convenient, and familiar to users of functional programming languages.

Every natural number is either `Zero` or `Succ(x)`, and so you can define a function from the natural numbers to an arbitrary type by specifying a value in each of those cases:

```go
func Sub1(n Nat) Nat {
    switch n {
    case Zero:    Zero
    case Succ(x): x
    }
}

func IsZero(n Nat) Bool {
    switch n {
    case Zero:    true
    case Succ(_): false
    }
}

theorem Sub1Zero() Sub1(0) == 0 { rfl }
theorem Sub1Succ(x Nat) Sub1(Nat.Succ(x)) == x { rfl }
theorem Sub1Seven() Sub1(7) == 6 { rfl }
theorem IsZeroPlus3(x Nat) IsZero(x + 3) == false { rfl }
```

As the theorems show, the equations used to define these functions hold definitionally. When the value of an argument is not needed, you write an underscore instead, which is known as a *wildcard pattern*.

Instead of `Zero` and `Succ`, we can use more familiar notation:

```go
func Sub1(n Nat) Nat {
    switch n {
    case 0:     0
    case x + 1: x
    }
}
```

Pattern matching works with any inductive type, such as products and option types. A pattern in braces matches the only constructor of a type:

```go
import "std/option"

var [A, B Type]

func Swap(p Prod[A, B]) Prod[B, A] {
    switch p {
    case {a, b}: {b, a}
    }
}

func Bar(o option.Option[Nat]) Nat {
    switch o {
    case Some(n): n + 1
    case None:    0
    }
}
```

Here we use it not only to define a function, but also to carry out a proof by cases:

```go
func Not(b Bool) Bool {
    switch b {
    case true:  false
    case false: true
    }
}

theorem NotNot(b Bool) Not(Not(b)) == b {
    exact switch b {
    case true:  Eq.Refl
    case false: Eq.Refl
    }
}
```

Pattern matching can also be used to destruct inductively defined propositions. This provides a compact way of unpacking hypotheses that make use of logical connectives.

```go
theorem AndSwap(p, q Prop, h p && q) q && p {
    exact switch h {
    case {h1, h2}: And{h2, h1}
    }
}

theorem OrSwap(p, q Prop, h p || q) q || p {
    exact switch h {
    case Inl(hp): Or.Inr(hp)
    case Inr(hq): Or.Inl(hq)
    }
}
```

In all these examples, pattern matching was used to carry out a single case distinction. More interestingly, patterns can involve nested constructors, as in the following example.

```go
func Sub2(n Nat) Nat {
    switch n {
    case 0:     0
    case 1:     0
    case x + 2: x
    }
}

theorem Sub2Plus2(x Nat) Sub2(x + 2) == x { rfl }

theorem Sub2Five() Sub2(5) == 3 { rfl }
```

The compiler first splits on cases as to whether the input is zero or a successor. It then does a case split on the predecessor. It determines the necessary case splits from the patterns that are presented to it, and raises an error if the patterns fail to exhaust the cases. The defining equations again hold definitionally. You can write `#print Sub2` to see how the function was compiled to eliminators.

Here is another example of nested pattern matching, on a proof:

```go
theorem ExistsOr[A Type](p, q func(A) Prop, h exists(x A) p(x) || q(x)) (exists(x A) p(x)) || (exists(x A) q(x)) {
    exact switch h {
    case Intro(x, Inl(px)): Or.Inl(Exists.Intro(x, px))
    case Intro(x, Inr(qx)): Or.Inr(Exists.Intro(x, qx))
    }
}
```

A `switch` can process several values at once. The values and the patterns are separated by commas:

```go
func Foo(m, n Nat) Nat {
    switch m, n {
    case 0, _:         0
    case _ + 1, 0:     1
    case _ + 1, _ + 1: 2
    }
}

func Bar(xs, ys List[Nat]) Nat {
    switch xs, ys {
    case Nil, Nil:               0
    case Cons(a, _), Nil:        a
    case Nil, Cons(b, _):        b
    case Cons(a, _), Cons(b, _): a + b
    }
}
```

In the following example, splitting occurs on only the first argument, even though the second is included among the patterns:

```go
func And2(a, b Bool) Bool {
    switch a, b {
    case true, x:  x
    case false, _: false
    }
}
```

Mathkick can also handle more complex forms of pattern matching, in which arguments to dependent types pose additional constraints on the various cases. Such examples are considered in the section on [dependent pattern matching](#dependent-pattern-matching).

## Wildcards and Overlapping Patterns

Consider one of the examples from the last section. An alternative presentation is:

```go
func Foo(m, n Nat) Nat {
    switch m, n {
    case 0, _: 0
    case _, 0: 1
    default:   2
    }
}

theorem Foo00() Foo(0, 0) == 0 { rfl }
theorem Foo01(n Nat) Foo(0, n+1) == 0 { rfl }
theorem Foo10(m Nat) Foo(m+1, 0) == 1 { rfl }
theorem Foo11(m, n Nat) Foo(m+1, n+1) == 2 { rfl }
```

Here the patterns overlap; for example, the pair of arguments `0, 0` matches all three cases. But Mathkick handles the ambiguity by using the first applicable case, so the net result is the same. In particular, the equations above hold definitionally. The clause `default` matches everything, as `case _, _` does.

Some functional programming languages support *incomplete patterns*. In these languages, the interpreter produces an exception or returns an arbitrary value for incomplete cases. We can simulate the arbitrary value approach using the type class `Inhabited`. Roughly, an instance of `Inhabited[A]` is a witness to the fact that there is an element of `A`; it provides the element `Inhabited.Default`. We will return to it in the chapter on [type classes](10_type_classes.md#type-classes).

We can also use the type `Option[A]` to simulate incomplete patterns. The idea is to return `Some(a)` for the provided patterns, and use `None` for the incomplete cases. The following example demonstrates both approaches.

```go
import . "std/option"

func F1(m, n Nat) Nat {
    switch m, n {
    case 0, _: 1
    case _, 0: 2
    default:   Inhabited.Default // the "incomplete" case
    }
}

theorem F1Default(a, b Nat) F1(a+1, b+1) == Inhabited.Default { rfl }

func F2(m, n Nat) Option[Nat] {
    switch m, n {
    case 0, _: Some(1)
    case _, 0: Some(2)
    default:   None // the "incomplete" case
    }
}

theorem F2None(a, b Nat) F2(a+1, b+1) == Option.None { rfl }
```

If you leave out any of the cases in a definition, the error message will let you know what has not been covered:

<!-- errors -->
```go
func Bar(n Nat, xs List[Nat], c Bool) Nat {
    switch n, xs, c { // ERROR "missing case 0, {}, true"
    case 0, _, false:          0
    case 0, Cons(b, _), _:     b
    case a + 1, Nil, false:    a
    case a + 1, Nil, true:     a + 1
    case a + 1, Cons(b, _), _: a + b
    }
}
```

## Structural Recursion and Induction

What makes the `switch` powerful is that it also supports recursive definitions. In the next sections, we will describe, respectively:

- structurally recursive definitions
- well-founded recursive definitions
- mutually recursive definitions

The body of a function `f` can involve recursive calls to `f`. In this section, we will deal with *structural recursion*, in which the arguments of these calls are subterms of the patterns. The idea is that they are structurally smaller, and hence appear in the inductive type at an earlier stage. Here are some examples of structural recursion from the last chapter:

```go
func add(m, n Nat) Nat {
    switch n {
    case Zero:    m
    case Succ(k): Succ(add(m, k))
    }
}

theorem AddZero(m Nat) add(m, Zero) == m { rfl }
theorem AddSucc(m, n Nat) add(m, Succ(n)) == Nat.Succ(add(m, n)) { rfl }

theorem ZeroAdd(n Nat) add(Zero, n) == n {
    exact switch n {
    case Zero:    Eq.Refl
    case Succ(k): CongrArg(Nat.Succ, ZeroAdd(k))
    }
}

func mul(n, m Nat) Nat {
    switch m {
    case Zero:    Zero
    case Succ(k): add(mul(n, k), n)
    }
}
```

The proof of `ZeroAdd` makes it clear that proof by induction is really a form of recursion. The proof for `Succ(k)` uses the theorem itself, for the smaller number `k`.

The example above shows that the defining equations for `add` hold definitionally, and the same is true of `mul`. In other situations, however, equations hold only *propositionally*, which is to say, they are theorems that must be applied explicitly. Mathkick generates such theorems for every recursive function, with the names `add.Eq1`, `add.Eq2`, and so on. You rarely use them directly; rather, the tactics `simp` and `unfold` use them when they are given the name of the function. The following proof of `ZeroAdd` works this way:

<!-- continue -->
```go
theorem ZeroAddSimp(n Nat) add(0, n) == n {
    induction n {
    case Zero:        simp add
    case Succ(k, ih): simp add, ih
    }
}
```

A more interesting example of structural recursion is given by the Fibonacci function.

```go
func Fib(n Nat) Nat {
    switch n {
    case 0:     1
    case 1:     1
    case n + 2: Fib(n + 1) + Fib(n)
    }
}

theorem FibSucc(n Nat) Fib(n + 2) == Fib(n+1) + Fib(n) { rfl }

#eval Fib(7)   // 21
#eval Fib(100) // 573147844013817084101
```

Here, the value of the function at `n + 2` (which is definitionally equal to `Succ(Succ(n))`) is defined in terms of the values at `n + 1` and `n`. In most languages, this is a notoriously inefficient way of computing the Fibonacci function, with an execution time that is exponential in `n`. In Mathkick it is fast.

The reason is that structural recursion is compiled to *course-of-values* recursion, using the constants `Below` and `BRecOn` that are automatically generated with each inductively defined type. You can get a sense of how it works by looking at the types of `Nat.Below` and `Nat.BRecOn`:

```go
#check Nat.Below
// Nat.Below[u Level, motive Nat -> Sort(u)](t Nat) Sort(max(1, u))
#check Nat.BRecOn
// Nat.BRecOn[u Level, motive Nat -> Sort(u)](t Nat, F func(t1 Nat) Nat.Below(t1) -> motive(t1)) motive(t)
```

The type `Nat.Below[motive: C](3)` is a data structure that stores elements of `C(0)`, `C(1)`, and `C(2)`. The course-of-values recursion is implemented by `Nat.BRecOn`. It enables us to define the value of a dependent function at a particular input `n` in terms of all the previous values of the function, presented as an element of `Nat.Below[motive: C](n)`. Each previous value is computed only once.

Another good example of a recursive definition is the function that appends lists. The second function below adds elements of the first list to elements of the second list, until one of the two lists runs out. It works for any type with an addition; the parameter `[_ Add[A]]` is explained in the chapter on [type classes](10_type_classes.md#type-classes).

```go
var [A Type]

func Append(xs, ys List[A]) List[A] {
    switch xs {
    case Nil:        ys
    case Cons(a, t): Cons(a, Append(t, ys))
    }
}

theorem AppendExample() Append(List[Nat]{1, 2, 3}, {4, 5}) == {1, 2, 3, 4, 5} { rfl }

func ListAdd[_ Add[A]](xs, ys List[A]) List[A] {
    switch xs, ys {
    case Nil, _:                 Nil
    case _, Nil:                 Nil
    case Cons(a, s), Cons(b, t): Cons(a+b, ListAdd(s, t))
    }
}

#eval ListAdd(List[Nat]{1, 2, 3}, {4, 5, 6, 6, 9, 10}) // {5, 7, 9}
```

You are encouraged to experiment with similar examples in the exercises below.

## Auxiliary Recursive Functions

Sometimes the recursion is done by an auxiliary function, for example a loop that collects its result in an additional parameter. There are no local recursive functions, so the loop is a function of its own. A name that starts with a small letter keeps it private to the package.

```go
import _ "std/list"

var [A Type]

func replicateLoop(a A, n Nat, xs List[A]) List[A] {
    switch n {
    case 0:     xs
    case n + 1: replicateLoop(a, n, Cons(a, xs))
    }
}

func Replicate(n Nat, a A) List[A] { replicateLoop(a, n, Nil) }

#eval Replicate(3, "a") // {"a", "a", "a"}
```

To prove a property of `Replicate` by induction, we first prove a more general one of the loop. The induction hypothesis is needed for another list `xs`, so we ask for it with `generalizing xs`:

<!-- continue -->
```go
theorem lengthLoop(a A, n Nat, xs List[A]) replicateLoop(a, n, xs).Length() == n + xs.Length() {
    induction n generalizing xs {
    case Zero: simp replicateLoop
    case Succ(k, ih):
        unfold replicateLoop
        rewrite ih
        simp
    }
}

theorem LengthReplicate(n Nat, a A) Replicate(n, a).Length() == n { exact lengthLoop(a, n, Nil) }
```

## Well-Founded Recursion and Induction

When structural recursion cannot be used, we can prove termination using well-founded recursion. We need a well-founded relation and a proof that each recursive application is decreasing with respect to this relation. Dependent type theory is powerful enough to encode and justify well-founded recursion. Let us start with the logical background that is needed to understand how it works.

The prelude defines two predicates, `Acc[A, r](a)` and `WellFounded[A, r]`, where `r` is a binary relation on a type `A`, and `a` is an element of type `A`.

```go
#check Acc         // Acc[u Level, A Sort(u), r A -> A -> Prop](x A) Prop
#check WellFounded // WellFounded[u Level, A Sort(u), r A -> A -> Prop]() Prop
```

The first is an inductively defined predicate. According to its definition, `Acc[A, r](x)` is equivalent to `forall(y A) r(y, x) -> Acc[A, r](y)`. If you think of `r(y, x)` as denoting a kind of order relation, "`y` is before `x`", then `Acc[A, r](x)` says that `x` is accessible from below, in the sense that all its predecessors are accessible. In particular, if `x` has no predecessors, it is accessible. Given any type `A`, we should be able to assign a value to each accessible element of `A`, recursively, by assigning values to all its predecessors first.

The statement that `r` is well-founded is exactly the statement that every element of the type is accessible. By the above considerations, if `r` is a well-founded relation on a type `A`, we should have a principle of well-founded recursion on `A`, with respect to the relation `r`. And, indeed, we do: `WellFounded.Fix` serves exactly that purpose.

```go
#check WellFounded.Fix
// WellFounded.Fix[u, v Level, A Sort(u), r A -> A -> Prop, C A -> Sort(v)](hwf WellFounded[A, r], F func(x A) (func(y A) r(y, x) -> C(y)) -> C(x), x A) C(x)
```

There is a long cast of characters here, but the first ones we have already seen: the type, `A`, the relation, `r`, and the assumption, `hwf`, that `r` is well-founded. The parameter `C` represents the motive of the recursive definition: for each element `x`, we would like to construct an element of `C(x)`. The function `F` provides the inductive recipe for doing that: it tells us how to construct an element of `C(x)`, given elements of `C(y)` for each predecessor `y` of `x`.

Note that `WellFounded.Fix` works equally well as an induction principle. It says that if the relation is well-founded and you want to prove `C(x)` for all `x`, it suffices to show that for an arbitrary `x`, if we have `C(y)` for all `y` before `x`, then we have `C(x)`.

Mathkick knows that the usual order `<` on the natural numbers is well founded. It also knows a number of ways of constructing new well-founded orders from others, for example, using lexicographic order.

Here is division on the natural numbers, defined by hand:

```go
theorem DivLemma[x, y Nat](h 0 < y && y <= x) x - y < x { omega }

func DivF(x Nat, f func(x1 Nat, h x1 < x) Nat -> Nat, y Nat) Nat {
    if h := 0 < y && y <= x { f(x-y, DivLemma(h), y) + 1 } else { 0 }
}

func DivFix(x, y Nat) Nat {
    NatLtWf().Fix[C: func(_ Nat) { Nat -> Nat }](DivF, x, y)
}

#eval DivFix(8, 2) // 4
```

The definition is somewhat inscrutable. Here the recursion is on `x`, and `DivF(x, f)` returns the "divide by `y`" function for that fixed `x`. You have to remember that the second argument to `DivF`, the recipe for the recursion, is a function that is supposed to return the divide by `y` function for all values `x1` smaller than `x`.

The clause `decreasing` makes definitions like this more convenient. It stands after the result type, and gives a *measure*, which every recursive call has to make smaller:

```go
func Div(x, y Nat) Nat decreasing x {
    if h := 0 < y && y <= x { Div(x-y, y) + 1 } else { 0 }
}

#eval Div(8, 2) // 4
```

For the recursive call, Mathkick has to prove `x - y < x`. It does so by itself, with the tactic `omega`, from the hypothesis `h` that the `if` provides. If you omit the clause, Mathkick only tries structural recursion, and tells you that it failed:

<!-- errors -->
```go
func NatToBin(n Nat) List[Nat] {
    switch n {
    case 0:     {0}
    case 1:     {1}
    case n + 2: Cons(n%2, NatToBin((n + 2)/2)) // ERROR "cannot prove termination of NatToBin: in this call, \(n \+ 2\)/2 is not structurally smaller than n"
    }
}
```

A definition by well-founded recursion comes with its equation as well, and you can use the tactics `unfold` and `simp` to apply it:

<!-- continue -->
```go
func Div(x, y Nat) Nat decreasing x {
    if h := 0 < y && y <= x { Div(x-y, y) + 1 } else { 0 }
}

theorem DivEq(x, y Nat, h 0 < y && y <= x) Div(x, y) == Div(x-y, y) + 1 {
    unfold Div
    simp h
}
```

The following example is similar: it converts any natural number to a binary expression, represented as a list of 0's and 1's.

```go
import _ "std/list"

func NatToBin(n Nat) List[Nat] decreasing n {
    switch n {
    case 0:     {0}
    case 1:     {1}
    case n + 2: NatToBin((n + 2) / 2).Append({n % 2})
    }
}

#eval NatToBin(1234567) // {1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1}
```

As another example, we observe that Ackermann's function can be defined directly, because it is justified by the well-foundedness of the lexicographic order on pairs of natural numbers. The measure `{x, y}` stands for this order: a call must make `x` smaller, or keep `x` and make `y` smaller.

```go
func Ack(x, y Nat) Nat decreasing {x, y} {
    switch x, y {
    case 0, y:         y + 1
    case x + 1, 0:     Ack(x, 1)
    case x + 1, y + 1: Ack(x, Ack(x+1, y))
    }
}

#eval Ack(3, 5) // 253
```

The measure can be any expression. In the following example, `i` grows, and we prove termination by the fact that `n - i` decreases:

```go
func SumUpTo(n, i Nat) Nat decreasing n - i {
    if h := i < n { i + SumUpTo(n, i+1) } else { 0 }
}

#eval SumUpTo(11, 0) // 55
```

If the default proof fails, you can provide your own, in a `proof` block after the measure. It is run for each recursive call:

```go
theorem DivLemma[x, y Nat](h 0 < y && y <= x) x - y < x { omega }

func Div(x, y Nat) Nat decreasing x proof { apply DivLemma; assumption } {
    if h := 0 < y && y <= x { Div(x-y, y) + 1 } else { 0 }
}
```

A proof by `sorry` instructs Mathkick to "trust" us that the function terminates. Recall that this is equivalent to using a new axiom, and should be avoided. In the following example, we use it to prove `False`:

<!-- errors -->
```go
theorem Unsound(x Nat) False decreasing x proof { sorry } { // WARNING "sorry"
    exact Unsound(x + 1)
}

#axioms Unsound // Unsound depends on axioms: SorryAx
```

Summary:

- If there is no `decreasing`, the recursion has to be structural.
- The measure of `decreasing` is a natural number, a tuple of measures, ordered lexicographically, or a value of any type with an instance of `WellFoundedRelation`.
- By default, Mathkick proves that the measure decreases from the hypotheses in scope, by computation, and with `omega`. If that fails, the error message shows what remains to be proved. You can then name a needed fact with `h := …` before the call, so that it is in scope, or provide a proof in a `proof` block.

## Induction on Recursive Functions

Proofs about functions typically follow the recursive structure of the function itself. For `Ack`, that means induction on `x`, and, in the case of a successor, on `y`. The hypothesis for `x` is needed for every `y`, hence `generalizing`:

```go
func Ack(x, y Nat) Nat decreasing {x, y} {
    switch x, y {
    case 0, y:         y + 1
    case x + 1, 0:     Ack(x, 1)
    case x + 1, y + 1: Ack(x, Ack(x+1, y))
    }
}

theorem AckGtZero(x, y Nat) Ack(x, y) > 0 {
    induction x generalizing y {
    case Zero:
        unfold Ack
        omega
    case Succ(x, ih):
        cases y {
        case Zero:    unfold Ack; exact ih(1)
        case Succ(y): unfold Ack; exact ih(_)
        }
    }
}
```

A theorem can also call itself, in the same way as the function does, with the same measure. Then the calls provide the induction hypotheses:

<!-- continue -->
```go
theorem AckPos(x, y Nat) Ack(x, y) > 0 decreasing {x, y} {
    exact switch x, y {
    case 0, y:         proof { unfold Ack; omega }
    case x + 1, 0:     proof { unfold Ack; exact AckPos(x, 1) }
    case x + 1, y + 1: proof { unfold Ack; exact AckPos(x, Ack(x+1, y)) }
    }
}
```

For functions that are not recursive, it is enough to consider all cases. This function is a five-way boolean disjunction:

```go
func F(b1, b2, b3, b4, b5 Bool) Bool {
    switch b1, b2, b3, b4, b5 {
    case true, _, _, _, _: true
    case _, true, _, _, _: true
    case _, _, true, _, _: true
    case _, _, _, true, _: true
    case _, _, _, _, x:    x
    }
}

theorem FOr(b1, b2, b3, b4, b5 Bool) F(b1, b2, b3, b4, b5) == or(b1, or(b2, or(b3, or(b4, b5)))) {
    cases b1
    all { cases b2 }
    all { cases b3 }
    all { cases b4 }
    all { cases b5 }
    all { rfl }
}
```

## Mutual Recursion

Functions can be mutually recursive. Since declarations may come in any order, no special syntax is needed:

```go
func Even(n Nat) Bool {
    switch n {
    case 0:     true
    case n + 1: Odd(n)
    }
}

func Odd(n Nat) Bool {
    switch n {
    case 0:     false
    case n + 1: Even(n)
    }
}

theorem EvenSucc(a Nat) Even(a + 1) == Odd(a) { simp Even }
theorem OddSucc(a Nat) Odd(a + 1) == Even(a) { simp Odd }

theorem EvenEqNotOdd(a Nat) Even(a) == not(Odd(a)) {
    induction a {
    case Zero: rfl
    case Succ(k, ih):
        rewrite EvenSucc, OddSucc, ih
        cases Odd(k)
        all { rfl }
    }
}
```

What makes this a mutual definition is that `Even` is defined recursively in terms of `Odd`, while `Odd` is defined recursively in terms of `Even`. Under the hood, both are compiled to eliminators. The internals are meant to be hidden from users; the canonical way to make use of such definitions is to use `simp` or `unfold`, as we did above.

Now consider the mutually defined predicates from the last chapter. They have the same names of constructors, and `cases` tells which ones are possible:

```go
type Even inductive(n Nat) Prop {
    Zero           : Even(0)
    Succ(h Odd(n)) : Even(n + 1)
}

type Odd inductive(n Nat) Prop {
    Succ(h Even(n)) : Odd(n + 1)
}

theorem NotOddZero() !Odd(0) {
    intro h
    cases h
}

theorem EvenOfOddSucc(n Nat, h Odd(n + 1)) Even(n) {
    cases h {
    case Succ(h): exact h
    }
}

theorem OddOfEvenSucc(n Nat, h Even(n + 1)) Odd(n) {
    cases h {
    case Succ(h): exact h
    }
}
```

In the first proof, no constructor of `Odd` can produce a proof of `Odd(0)`, so there is no case left.

For another example, suppose we use a nested inductive type to define a set of terms inductively, so that a term is either a constant (with a name given by a string), or the result of applying a function to a list of terms. We can then use a mutual recursive definition to count the number of constants occurring in a term, as well as the number occurring in a list of terms. The type `Term.List` stands for `List[Term]` in the arguments of a constructor, and has the same constructors.

```go
type Term inductive {
    Const(name String)
    App(f String, args List[Term])
}

func (t Term) NumConsts() Nat {
    switch t {
    case Const(_):   1
    case App(_, cs): cs.NumConsts()
    }
}

func (cs Term.List) NumConsts() Nat {
    switch cs {
    case Nil:         0
    case Cons(c, cs): c.NumConsts() + cs.NumConsts()
    }
}

func Sample() Term { Term.App("f", {Term.App("g", {Term.Const("x")}), Term.Const("y")}) }

#eval Sample.NumConsts() // 2
```

As a final example, we define a function `ReplaceConst` that replaces a constant `a` with `b` in a term, and then prove that the number of constants is the same. Note that our proof uses mutual recursion (that is, induction).

<!-- continue -->
```go
func (t Term) ReplaceConst(a, b String) Term {
    switch t {
    case Const(c):   Term.Const(if a == c { b } else { c })
    case App(f, cs): Term.App(f, cs.ReplaceConst(a, b))
    }
}

func (cs Term.List) ReplaceConst(a, b String) Term.List {
    switch cs {
    case Nil:         Nil
    case Cons(c, cs): Cons(c.ReplaceConst(a, b), cs.ReplaceConst(a, b))
    }
}

theorem (e Term) SameNumConsts(a, b String) e.ReplaceConst(a, b).NumConsts() == e.NumConsts() {
    cases e {
    case Const(c):   rfl
    case App(f, cs): unfold Term.ReplaceConst, Term.NumConsts; exact cs.SameNumConsts(a, b)
    }
}

theorem (es Term.List) SameNumConsts(a, b String) es.ReplaceConst(a, b).NumConsts() == es.NumConsts() {
    cases es {
    case Nil: rfl
    case Cons(c, cs):
        unfold Term.List.ReplaceConst, Term.List.NumConsts
        rewrite c.SameNumConsts(a, b), cs.SameNumConsts(a, b)
    }
}
```

## Dependent Pattern Matching

All the examples of pattern matching we considered in the section on [pattern matching](#pattern-matching) can easily be written using `CasesOn`. However, this is often not the case with indexed inductive families such as `Vect[A](n)`, since case splits impose constraints on the values of the indices. To understand the difficulty, consider what it would take to define a function `Tail` which takes a vector of type `Vect[A](n + 1)` and deletes the first element.

A first thought might be to use the function `Vect.CasesOn`. But what value should we return in the `Nil` case? Something funny is going on: if `v` has type `Vect[A](n + 1)`, it *can't* be `Nil`, but it is not clear how to tell that to `Vect.CasesOn`.

One solution is to define an auxiliary function:

```go
type Vect[A Type] inductive(n Nat) {
    Nil                      : Vect[A](0)
    Cons(a A, as Vect[A](n)) : Vect[A](n + 1)
}

var [A, B, C Type, n Nat]

func TailAux[m Nat](v Vect[A](m), h m == n + 1) Vect[A](n) {
    Vect.CasesOn[motive: func(x Nat, _ Vect[A](x)) { x == n + 1 -> Vect[A](n) }](
        v,
        func(h 0 == n + 1) { Nat.NoConfusion(h) },
        func[k Nat](a A, as Vect[A](k), h k + 1 == n + 1) {
            Nat.NoConfusion(h, func(h1 k == n) { Cast(CongrArg(Vect[A], h1), as) })
        },
        h,
    )
}
```

In the `Nil` case, `m` is instantiated to `0`, and `Nat.NoConfusion` makes use of the fact that `0 == n + 1` cannot occur. Otherwise, the vector is of the form `Cons(a, as)`, and we can simply return `as`, after casting it from a vector of length `k` to a vector of length `n`. The hypothesis `h` communicates the relationship between `n` and the index of the vector.

The function `Tail` is, however, easy to define using `switch`, which generates all the boilerplate code automatically for us. Here are a number of similar examples:

<!-- continue -->
```go
func (v Vect[A](n + 1)) Head() A {
    switch v {
    case Cons(a, _): a
    }
}

func (v Vect[A](n + 1)) Tail() Vect[A](n) {
    switch v {
    case Cons(_, as): as
    }
}

theorem (v Vect[A](n + 1)) Eta() Vect.Cons(v.Head(), v.Tail()) == v {
    exact switch v {
    case Cons(_, _): Eq.Refl
    }
}

func (v Vect[A](n)) Map(f func(A, B) C, w Vect[B](n)) Vect[C](n) {
    switch v, w {
    case Nil, Nil:                 Nil
    case Cons(a, as), Cons(b, bs): Cons(f(a, b), as.Map(f, bs))
    }
}

func (v Vect[A](n)) Zip(w Vect[B](n)) Vect[Prod[A, B]](n) {
    switch v, w {
    case Nil, Nil:                 Nil
    case Cons(a, as), Cons(b, bs): Cons({a, b}, as.Zip(bs))
    }
}
```

Note that we omit "unreachable" cases, such as `Nil` in `Head`, or a `Nil` with a `Cons` in `Map`: both vectors have the same length. The automatically generated definitions for indexed families are far from straightforward; `#print Vect.Map` shows one. The function `Map` is even more tedious to define by hand than `Tail`. We encourage you to try it, using `Vect.BRecOn`, `Vect.CasesOn`, and `Nat.NoConfusion`.

## Indices in Patterns

The recursion in `Map` changes the length `n`: the call `as.Map(f, bs)` is about vectors of a smaller length. Yet `n` is neither mentioned in the `switch` nor passed in the call. It is an implicit parameter, and the case split on a vector replaces it by `0` or by the successor of a number.

The index of a type does not even need to be a variable or a constructor. In the following example, we declare an inductive type that defines the property of "being in the image of `f`". You can view an element of the type `ImageOf[A, B, f](b)` as evidence that `b` is in the image of `f`, whereby the constructor `Imf` is used to build such evidence. We can then define any function `f` with an "inverse", which takes anything in the image of `f` to an element that is mapped to it.

```go
type ImageOf[A, B Type, f func(A) B] inductive(b B) {
    Imf(a A) : ImageOf[A, B, f](f(a))
}

func Inverse[A, B Type, f func(A) B](b B, im ImageOf[A, B, f](b)) A {
    switch im {
    case Imf(a): a
    }
}
```

In the case `Imf(a)`, `b` is known to be `f(a)`. This term plays no role in the pattern matching, and you do not write it.

## Switch Expressions

So far, the `switch` was the whole body of a function. But it can be used anywhere in an expression, and with arbitrary values.

```go
func IsNotZero(m Nat) Bool {
    switch m {
    case 0:     false
    case _ + 1: true
    }
}

func Filter[A Type](p func(A) Bool, xs List[A]) List[A] {
    switch xs {
    case Nil: Nil
    case Cons(a, as):
        switch p(a) {
        case true:  Cons(a, Filter(p, as))
        case false: Filter(p, as)
        }
    }
}

#eval Filter(IsNotZero, {1, 0, 0, 3, 0}) // {1, 3}

func Foo(n Nat, b, c Bool) Nat {
    5 + switch n - 5, and(b, c) {
    case 0, true:      0
    case m + 1, true:  m + 7
    case 0, false:     5
    case m + 1, false: m + 3
    }
}

#eval Foo(7, true, false) // 9
```

A `switch` with a single case can be written as an assignment. These two definitions have the same effect:

```go
func Bar1(p Prod[Nat, Nat]) Nat {
    switch p {
    case {m, n}: m + n
    }
}

func Bar2(p Prod[Nat, Nat]) Nat {
    m, n := p
    m + n
}
```

These variations are equally useful for destructing propositions:

```go
var p, q func(Nat) Prop

theorem Exists1(h1 exists(x Nat) p(x), h2 exists(y Nat) q(y)) exists(x, y Nat) p(x) && q(y) {
    exact switch h1, h2 {
    case {x, px}, {y, qy}: {x, y, px, qy}
    }
}

theorem Exists2(h1 exists(x Nat) p(x), h2 exists(y Nat) q(y)) exists(x, y Nat) p(x) && q(y) {
    x, px := h1
    y, qy := h2
    exact {x, y, px, qy}
}

theorem Exists3() (exists(x Nat) p(x)) -> (exists(y Nat) q(y)) -> exists(x, y Nat) p(x) && q(y) {
    intro {x, px}, {y, qy}
    exact {x, y, px, qy}
}
```

## Exercises

1. Define addition, multiplication, and exponentiation on your own type of natural numbers. Then derive some of their basic properties, by recursive theorems.

2. Similarly, define some basic operations on lists (like the function `Reverse`) and prove theorems about lists by induction (such as the fact that `xs.Reverse().Reverse() == xs` for any list `xs`).

3. Define your own function to carry out course-of-values recursion on the natural numbers. Similarly, see if you can figure out how to define `WellFounded.Fix` on your own.

4. Following the examples in the section on [dependent pattern matching](#dependent-pattern-matching), define a function that will append two vectors. This is tricky; you will have to think about the length of the result.

5. Write an evaluator and a simplifier for arithmetic expressions, as described below.

Consider the following type of arithmetic expressions. The idea is that `Var(n)` is a variable, `v(n)`, and `Const(n)` is the constant whose value is `n`.

```go
type Expr inductive {
    Const(n Nat)
    Var(n Nat)
    Plus(a, b Expr)
    Times(a, b Expr)
}

func SampleExpr() Expr {
    Expr.Plus(Expr.Times(Expr.Var(0), Expr.Const(7)), Expr.Times(Expr.Const(2), Expr.Var(1)))
}
```

Here `SampleExpr` represents `v(0)*7 + 2*v(1)`. Write a function `Eval(v func(Nat) Nat)` that evaluates such an expression, evaluating each `Var(n)` to `v(n)`. With 5 for `v(0)` and 6 for `v(1)`, the value of `SampleExpr` should be 47.

Implement "constant fusion", a procedure that simplifies subterms like `5 + 7` to `12`. First write an auxiliary function `SimpConst`, which replaces a sum or a product of two constants by a constant, and returns any other expression unchanged. Using it, define a function `Fuse`: to simplify a sum or a product, first simplify the arguments recursively, and then apply `SimpConst` to try to simplify the result.

Finally, prove that both functions preserve the value: `e.SimpConst().Eval(v) == e.Eval(v)`, and `e.Fuse().Eval(v) == e.Eval(v)`.

You can find solutions in [examples/tpil/recursion/exercises.math](../examples/tpil/recursion/exercises.math).
