# Interacting with Mathkick

You are now familiar with the fundamentals of dependent type theory, both as a language for defining mathematical objects and a language for constructing proofs. The one thing you are missing is a mechanism for defining new data types. We will fill this gap in the next chapter, which introduces the notion of an *inductive data type*. But first, in this chapter, we take a break from the mechanics of type theory to explore some pragmatic aspects of interacting with Mathkick.

Not all of the information found here will be useful to you right away. We recommend skimming this chapter to get a sense of the features, and then returning to it as necessary.

## Messages

The command `mkick prove` checks a file, a package, or a tree of packages:

```sh
mkick prove file.math   # one file
mkick prove dir         # the package in a directory
mkick prove dir/...     # all packages below a directory
```

It produces three kinds of messages:

- **Errors** mean that a declaration was rejected. Examples include syntax errors, such as a missing `)`, type errors, and proofs that do not prove their statement.
- **Warnings** describe potential problems, such as the presence of `sorry`. The code is accepted, but warnings deserve careful attention.
- **Notes** give more information about the message before them, such as the goals at a tactic that failed.

Besides, directives such as `#check` and `#eval` print their results. If there is nothing to report, `mkick prove` prints nothing.

A message starts with the file, line, and column it is about. For example, this theorem is wrong, since `n + 1` is not equal to `n`:

<!-- errors -->
```go
theorem Wrong(n Nat) n + 1 == n {
    rfl // ERROR "not definitionally equal"
}

func f(x Nat) Nat { x + "a" } // ERROR "type mismatch"
```

The second error looks as follows:

```
example.math:5:25: error: type mismatch
    5 | func f(x Nat) Nat { x + "a" }
      |                         ^
example.math:5:25: note: expected Nat
example.math:5:25: note: found    String
```

A package that is accepted without any message is cached, so checking it again is fast. A computation may need more time or memory than you have. The options `-timeout` and `-maxmem` limit both, and `-v` makes automated tactics tell what they tried.

The command `mkick fmt -w file.math` formats a file, as `gofmt` does for Go. It indents with four spaces, aligns comments and cases, and replaces Unicode symbols such as `∧` by the operators.

An editor shows the messages as you type. The [VS Code extension](../doc/Editor.md) also shows the goals at the cursor in a panel, the type and the documentation of the name under the mouse, and completes names. Other editors can do the same through the language server, `mkick lsp`.

## Importing Packages

Definitions and theorems are grouped in packages, as in Go, and a package is a directory. Every package sees the *prelude*, which includes a number of fundamental definitions and theorems, such as those about the logical connectives, `Nat`, and `Int`. As a result, many of the examples in this book work "out of the box". Other packages need to be imported, at the beginning of a file. The paths of the standard library start with `std/`:

```go
import (
    "std/list"
    "std/logic"
)

theorem NotNil(x Nat, h !(True && False)) !list.Mem(x, List.Nil) {
    exact func(m) { m }
}

#check logic.AndComm // logic.AndComm[a, b Prop]() a && b <-> b && a
```

An exported name of an imported package is used with the package's name, as `logic.AndComm`. A name is *exported* if it starts with a capital letter; only the package itself can use the others.

There are three variations, as in Go. `import l "std/logic"` gives the package another name in this file. `import . "std/logic"` makes its exported names available without a prefix. And `import _ "std/logic"` imports a package without using its names. That is useful for the methods it declares, such as `xs.Length()` for lists in `std/list`, its instances, and its `@simp` theorems.

```go
import . "std/logic"
import _ "std/list"

#check AndComm // AndComm[a, b Prop]() a && b <-> b && a

theorem LengthTwo() List[Nat]{1, 2}.Length() == 2 { rfl }
```

To write a project of several packages, put a file `mathkick.mod` into its top directory. It makes the directory a *module*, and contains one line with the module's path:

```
module example.com/proofs
```

Then a package in the subdirectory `algebra/group` is imported as `"example.com/proofs/algebra/group"`. Packages may not import each other in a cycle.

Within a package, the order of declarations does not matter. A theorem may use a lemma that is declared later, or in another file of the package.

## More on Variables

You saw in [Variables](02_dependent_type_theory.md#variables) that `var` declares variables that are inserted as parameters, as necessary. They are most useful in theorems:

```go
func Double(x Nat) Nat { x + x }

var x, y Nat

#check Double(y)     // Double(y) : Nat
#check Double(2 * x) // Double(2*x) : Nat

theorem DoubleAdd() Double(x + y) == Double(x) + Double(y) {
    unfold Double
    omega
}

#check DoubleAdd(y) // DoubleAdd(y) : func(y1 Nat) Double(y + y1) == Double(y) + Double(y1)

theorem DoubleMul() Double(x * y) == Double(x) * y {
    unfold Double
    rewrite Nat.RightDistrib
}
```

Mathkick detects the occurrence of `x` and `y` in the statements of the theorems, and inserts them automatically. Variables are only included in declarations whose signature mentions them. If the type of an included variable mentions another variable, that one is included too. An *instance variable*, as `[M Monoid]`, is included when what it is about is; see [Chapter 10](10_type_classes.md#type-classes).

## More on Names

Names of declarations are unique in a package, except that each type has a namespace of its own. So two types may have constructors or methods of the same name. `Nat.Add` and `Int.Add` are different functions, and there is no confusion in a call `x.Add(y)`, since the type of `x` tells which one is meant.

```go
func (s String) Join(t String) String { String.Mk(append(s.data, t.data)) }

func (a Bool) Join(b Bool) Bool { decide(a != b) }

func append(as, bs List[Char]) List[Char] {
    switch as {
    case Nil:        bs
    case Cons(a, t): Cons(a, append(t, bs))
    }
}

#check String.Join         // String.Join(s, t String) String
#check Bool.Join           // Bool.Join(a, b Bool) Bool
#eval "hello".Join(" you") // "hello you"
#eval true.Join(false)     // true
```

A theorem can have a receiver, too. The receiver may even be a proof, and then the theorem is used as a method of proofs of that form:

```go
theorem (h a && b) Swap[a, b Prop]() b && a { exact {h.right, h.left} }

theorem Use(p, q Prop, h p && q) q && p { exact h.Swap() }
```

Constructors live in the namespace of their type, as `List.Nil` or `Or.Inl`. When the expected type is known, the short name is enough: in `func f() List[Nat] { Cons(1, Nil) }`, both constructors are found in `List`.

## Attributes

The main function of Mathkick is to translate your input to formal expressions that are checked by the kernel for correctness, and then stored for later use. But some declarations have other effects as well. An *attribute*, written with `@` before a declaration, assigns such an additional meaning to it.

In [Using the Simplifier](05_tactics.md#using-the-simplifier), we saw that theorems can be marked with `@simp`, which makes them available for use by the simplifier. The following example defines the prefix relation on lists, proves that this relation is reflexive, and assigns the attribute `@simp` to that theorem.

```go
import _ "std/list"

var [A Type]

func IsPrefix(l1, l2 List[A]) Prop { exists(t List[A]) l1.Append(t) == l2 }

@simp
theorem IsPrefixSelf(as List[A]) IsPrefix(as, as) {
    exists List.Nil
    simp
}

theorem Prefix123() IsPrefix(List[Nat]{1, 2, 3}, {1, 2, 3}) { simp }
```

The simplifier then proves `IsPrefix({1, 2, 3}, {1, 2, 3})` by rewriting it to `True`. The attribute has effect in the whole package, and in any package that imports it.

These are the attributes:

| Attribute | Effect |
|:---|:---|
| `@simp` | `simp` uses the theorem |
| `@auto` | `auto` uses the theorem, or the constructors of the type |
| `@forward` | `saturate` uses the theorem |
| `@priority(n)` | gives an instance a priority, see [Chapter 10](10_type_classes.md#managing-type-class-inference) |
| `@class` | makes an inductive type a type class |
| `@derive(C, …)` | generates instances of classes for a type |

For another example, we can assign the operator `<=` to the prefix relation. This is done by an *instance*, which is explained in the chapter on [type classes](10_type_classes.md#type-classes).

<!-- continue -->
```go
instance LEList LE[List[A]] {le: IsPrefix}

theorem PrefixLe(as List[A]) as <= as { exact IsPrefixSelf(as) }
```

## More on Implicit Arguments

In [Implicit Arguments](02_dependent_type_theory.md#implicit-arguments), we saw that parameters in brackets are implicit: whenever you write `f`, and `f` has such parameters, their arguments are inferred. Definitions can hide implicit parameters. Consider the following example, which shows that a reflexive Euclidean relation is both symmetric and transitive.

```go
var [A Type]

func Reflexive(r func(A, A) Prop) Prop { forall(a A) r(a, a) }

func Symmetric(r func(A, A) Prop) Prop { forall[a, b A]() r(a, b) -> r(b, a) }

func Transitive(r func(A, A) Prop) Prop { forall[a, b, c A]() r(a, b) -> r(b, c) -> r(a, c) }

func Euclidean(r func(A, A) Prop) Prop { forall[a, b, c A]() r(a, b) -> r(a, c) -> r(b, c) }

var [r func(A, A) Prop]

theorem Th1(reflr Reflexive(r), euclr Euclidean(r)) Symmetric(r) {
    intro a, b, h
    exact euclr(h, reflr(a))
}

theorem Th2(symmr Symmetric(r), euclr Euclidean(r)) Transitive(r) {
    intro a, b, c, rab, rbc
    exact euclr(symmr(rab), rbc)
}

theorem Th3(reflr Reflexive(r), euclr Euclidean(r)) Transitive(r) {
    exact Th2(Th1(reflr, euclr), euclr)
}
```

The results are broken down into small steps: `Th1` shows that a relation that is reflexive and Euclidean is symmetric, and `Th2` shows that a relation that is symmetric and Euclidean is transitive. Then `Th3` combines the two results.

Notice how `euclr` is used in two ways. In `Th1` and `Th2`, it is called like a function, and its arguments `a`, `b`, and `c` are inferred. In `Th3`, it is passed on as it is, as a proof of `Euclidean(r)`, and no arguments are inserted.

Conversely, when a function type with implicit parameters is expected, and written as such, a term gets these parameters automatically:

```go
var [A Type]

theorem Symm[a, b A](h a == b) b == a { exact h.Symm() }

theorem Use(p Prop, f func(h forall[a, b A]() a == b -> b == a) p) p { exact f(Symm) }
```

There is a third kind of parameter, whose type is an interface. Such an argument is found by looking for an instance, as explained in the chapter on [type classes](10_type_classes.md#type-classes).

Every variable must be declared, as a parameter or with `var`. An unknown name in a signature is an error, and never becomes a parameter by itself.

## Notation

Identifiers can include any letters, such as Greek ones, digits, and subscripts, so `α`, `h₁`, and `x'` are names.

The set of operators is fixed, and you cannot define new ones. But you can give the operators a meaning for your own types: `+` works on every type with an instance of the interface `Add`, `<=` on every type with an instance of `LE`, and so on.

```go
type Point struct {
    x, y Nat
}

instance AddPoint Add[Point] {add: func(p, q Point) { Point{p.x + q.x, p.y + q.y} }}

#eval Point{1, 2} + Point{3, 4} // Point.Mk(4, 6)
```

These are the binary operators, from the tightest to the loosest:

| Operators | Associate to the |
|:---|:---|
| `^` | right |
| `*` `/` `%` `<<` `>>` `&` | left |
| `+` `-` `\|` `~` | left |
| `==` `!=` `<` `<=` `>` `>=` | do not associate |
| `&&` | right |
| `\|\|` | right |
| `->` | right |
| `<->` | does not associate |

Note that `^` is exponentiation, not exclusive or as in Go. The unary operators `-`, `!`, and `~` bind tighter than any binary operator but `^`. So `-x^2` is `-(x^2)`.

## Coercions

The type of natural numbers, `Nat`, is different from the type of integers, `Int`. But any natural number can be viewed as an integer. As in Go, such a conversion is written explicitly, with the name of the type:

```go
var m, n Nat
var i, j Int

#check i + Int(m)          // i + Int(m) : Int
#check i + Int(m) + Int(n) // i + Int(m) + Int(n) : Int
#check Int(m + n)          // Int(m + n) : Int
```

The conversion never happens silently: `i + m` is an error. So you always see where it is done, and that can matter: `Int(m - n)` subtracts natural numbers, so it is never negative, whereas `Int(m) - Int(n)` may be.

You can define coercions between your own types; see [Coercions using Type Classes](10_type_classes.md#coercions-using-type-classes).

## Displaying Information

There are a number of ways in which you can query Mathkick for information. You have already seen the most common ones:

| Directive | Effect |
|:---|:---|
| `#check e` | prints the type of an expression, or the signature of a declaration |
| `#eval e` | computes the value of an expression |
| `#reduce e` | simplifies any expression as far as possible |
| `#print name` | prints a declaration |
| `#axioms name` | lists the axioms a declaration depends on |

`#print` shows the body of a function, the constructors of a type, and the statement of a theorem:

```go
func foo[A Type](x A) A { x }

#check foo     // foo[A Type](x A) A
#print foo     // func foo[A Type](x A) A { x }
#print Eq.Symm // theorem Eq.Symm[u Level, A Sort(u), a, b A](h a == b) b == a
#print Eq
// type Eq[u Level, A Sort(u), a A](b A) Prop {
//   Refl[A Sort(u), a A]() a == a
// }
#axioms foo // foo depends on no axioms
```

## Using the Library

To use Mathkick effectively you will inevitably need to make use of definitions and theorems in the library. It is important for you to be familiar with its contents, so you know what is available to you. The editor can help you find things you need, but studying the contents of the library directly is often unavoidable. You can find its source in the directory [std](../std/README.md) of the Mathkick repository. The [Language Specification](../doc/Language_Specification.md#9-the-standard-library) lists its packages.

| Package | Contents |
|:---|:---|
| the prelude | the connectives, equality, `Nat`, `Int`, `Bool`, and their laws |
| `std/logic`, `std/classical`, `std/eq` | more laws of logic and equality, and classical reasoning |
| `std/list`, `std/option`, `std/prod`, `std/sum`, `std/fin`, `std/subtype`, `std/bool`, `std/strings` | data types and their laws |
| `std/nat`, `std/rat` | divisibility and primes, and the rational numbers |
| `std/order`, `std/algebra`, `std/set` | orders, algebraic structures, and sets |

The library follows general naming guidelines, to make it easier to guess the name of a theorem you need. The name of a theorem simply describes what it states, from left to right. Theorems about a type are methods of it:

```go
import _ "std/list"

#check Nat.ZeroAdd // Nat.ZeroAdd(n Nat) 0 + n == n
#check Nat.MulOne  // Nat.MulOne(n Nat) n*1 == n
#check Nat.LeOfSuccLeSucc
#check List.LengthAppend
```

Some words are used in many names: `Comm` and `Assoc` for commutative and associative laws, `Le` and `Lt` for `<=` and `<`, and `Of` before a hypothesis. So `LeOfSuccLeSucc` proves `n <= m` from the same fact about the successors.

We will see in the next chapters that defining structures and inductive types generates associated operations, and these are stored in the namespace of the type. For example, the product type comes with the following operations:

```go
#check Prod.Mk // Prod.Mk[u, v Level, A Type(u), B Type(v)](fst A, snd B) Prod[A, B]
#check Prod.Rec
```

The first is used to construct a pair. The second provides another mechanism for defining functions on a product, in terms of a function on the two components. Besides, there are the fields `p.fst` and `p.snd` of a pair `p`. With the propositions-as-types correspondence, logical connectives are also instances of inductive types, and so they have the same kind of operations, as `And.Mk`, `And.left`, `Or.Inl`, and `Exists.Intro`.

## Named Arguments

Arguments in brackets can be given by name, rather than by position. This is useful for an implicit parameter that Mathkick fails to infer, and it also improves the readability of your code. In this example, the predicate `p` of `eq.Subst` tells which occurrences of `a` are replaced:

```go
import "std/eq"

theorem SubstMiddle(a, b Nat, p func(Nat, Nat, Nat) Prop, h1 p(a, b, b), h2 b == a) p(a, a, b) {
    exact eq.Subst[p: func(x Nat) { p(a, x, b) }](h2, h1)
}
```

The fields of a structure can be given by name as well, in any order, as in Go: `Point{y: 1, x: 0}`. Ordinary arguments, in parentheses, have no names.

When explicit arguments can be inferred from the context, or are proofs that follow from the hypotheses, `...` as the last argument stands for all that remain:

```go
theorem Chain(a, b, c Nat, h1 a <= b, h2 b <= c) a <= c { exact Nat.LeTrans(_, b, _, ...) }
```

## Checking Proofs Independently

When somebody gives you a proof, what do you have to trust? Not the tactics, since the kernel checks what they build. But a file can still contain axioms, or theorems that use `sorry`. The directive `#axioms` tells you about both:

<!-- errors -->
```go
theorem Easy() 1 + 1 == 2 { rfl }

theorem Claim() 1 + 1 == 3 { sorry } // WARNING "sorry"

#axioms Easy  // Easy depends on no axioms
#axioms Claim // Claim depends on axioms: SorryAx
```

For more certainty, export the proof and check it again with a separate small program, which contains only the kernel:

```sh
mkick export -o proof.mathx ./...
mverify proof.mathx
```

See [Export.md](../doc/Export.md) for the details. In the end, what remains to be read by a person are the statements of the theorems, and the definitions they use.
