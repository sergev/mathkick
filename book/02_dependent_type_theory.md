# Dependent Type Theory

Dependent type theory is a powerful and expressive language. It lets you express complex mathematical assertions, write complex hardware and software specifications, and reason about both in a natural and uniform way. Mathkick is based on a version of dependent type theory known as the *Calculus of Constructions*, with a countable hierarchy of non-cumulative universes and inductive types. By the end of this chapter, you will understand much of what this means.

## Simple Type Theory

"Type theory" gets its name from the fact that every expression has an associated *type*. For example, in a given context, `x + 0` may denote a natural number and `f` may denote a function on the natural numbers. A natural number, of type `Nat`, is an unsigned integer without an upper limit.

Here are some examples of how you can declare objects and check their types.

```go
// Define some constants.

func m() Nat { 1 } // m is a natural number
func n() Nat { 0 }
func b1() Bool { true } // b1 is a Boolean
func b2() Bool { false }

// Check their types.

#check m           // m() Nat
#check n + 0       // n + 0 : Nat
#check m * (n + 0) // m*(n + 0) : Nat
#check b1          // b1() Bool
#check and(b1, b2) // and(b1, b2) : Bool
#check or(b1, b2)  // or(b1, b2) : Bool

// Evaluate.

#eval 5 * 4       // 20
#eval m + 2       // 3
#eval and(b1, b2) // false
```

As in Go, `//` starts a comment that extends to the end of the line, and `/* … */` encloses a longer one.

The `func` keyword declares a new constant or function. In the example above, `func m() Nat { 1 }` defines a constant `m` of type `Nat` whose value is `1`. There is no `return`: the body of a function is an expression, its value. The parentheses are required in the declaration, but a constant is used without them: `m` and `m()` mean the same.

Commands to the checker begin with the hash symbol, and are called *directives*. `#check` prints the type of an expression, after a colon. For the name of a declaration, it prints the declaration's signature instead. `#eval` evaluates an expression. Declaring some constants and checking and evaluating some expressions on your own is a good way to experiment with the system.

The Boolean functions are `and`, `or`, and `not`. The operators `&&`, `||`, and `!` have another meaning, which is explained in the [next chapter](03_propositions_and_proofs.md#propositions-and-proofs).

What makes simple type theory powerful is that you can build new types out of others. For example, if `A` and `B` are types, `A -> B` denotes the type of functions from `A` to `B`, and `Prod[A, B]` denotes the type of pairs of an element of `A` and an element of `B`, also known as the *Cartesian product*.

```go
#check Nat -> Nat            // Nat -> Nat : Type
#check func(Nat) Nat         // Nat -> Nat : Type
#check Nat -> Nat -> Nat     // Nat -> Nat -> Nat : Type
#check Nat -> (Nat -> Nat)   // Nat -> Nat -> Nat : Type
#check Prod[Nat, Nat] -> Nat // Prod[Nat, Nat] -> Nat : Type
#check (Nat -> Nat) -> Nat   // (Nat -> Nat) -> Nat : Type

#check Nat.Succ       // Nat.Succ(x Nat) Nat
#check Prod{0, 1}     // Prod.Mk(0, 1) : Prod[Nat, Nat]
#check Nat.Add        // Nat.Add(x, x1 Nat) Nat
#check Nat.Succ(2)    // Nat.Succ(2) : Nat
#check Nat.Add(3)     // Nat.Add(3) : Nat -> Nat
#check Nat.Add(5, 2)  // 5 + 2 : Nat
#check Prod{5, 9}.fst // Prod.Mk(5, 9).fst : Nat

#eval Nat.Succ(2)    // 3
#eval Nat.Add(5, 2)  // 7
#eval Prod{5, 9}.fst // 5
#eval Prod{5, 9}.snd // 9
```

The type of functions from natural numbers to natural numbers can be written with an arrow, `Nat -> Nat`, or as in Go, `func(Nat) Nat`. The arrow may also be entered as the Unicode symbol `→`; `mkick fmt`, which formats source files, turns it into `->`.

There are a few more things to notice here. First, the application of a function `f` to a value `x` is written `f(x)`, as `Nat.Succ(2)`. Second, arrows associate to the *right*: the type of `Nat.Add` is `Nat -> Nat -> Nat`, which is the same as `Nat -> (Nat -> Nat)`. So you can view `Nat.Add` as a function that takes a natural number and returns another function, which takes a natural number and returns a natural number. In type theory, this is generally more convenient than a function that takes a pair of natural numbers. For example, it allows you to "partially apply" the function: `Nat.Add(3)` has type `Nat -> Nat`, that is, it returns a function that waits for a second argument. So a call with two arguments, `Nat.Add(3, n)`, is the same as `Nat.Add(3)(n)`.

If `m` and `n` are natural numbers, `Prod{m, n}` is the ordered pair of `m` and `n`, of type `Prod[Nat, Nat]`. As for Go's structs, braces after a type name build a value. Conversely, if `p` is a pair, `p.fst` and `p.snd` are its two components.

## Types as objects

One way in which dependent type theory extends simple type theory is that types themselves, entities like `Nat` and `Bool`, are first-class citizens: they are objects too. For that to be the case, each of them also has to have a type.

```go
#check Nat                 // Nat() Type
#check Bool                // Bool() Type
#check Nat -> Bool         // Nat -> Bool : Type
#check List[Nat]           // List[Nat] : Type
#check (Nat -> Nat) -> Nat // (Nat -> Nat) -> Nat : Type
```

Each one of the expressions above is an object of type `Type`. You can also declare new constants and functions for types:

```go
func A() Type { Nat }

func B() Type { Bool }

func F(T Type) Type { List[T] }

func G(S, T Type) Type { Prod[S, T] }

#check A         // A() Type
#check F(A)      // F(A) : Type
#check F(Nat)    // F(Nat) : Type
#check G(A)      // G(A) : Type -> Type
#check G(A, B)   // G(A, B) : Type
#check G(A, Nat) // G(A, Nat) : Type
```

`List` and `Prod` are functions on types as well. Given any type `A`, the type `List[A]` denotes the type of lists of elements of type `A`. Their arguments are written in brackets, for a reason that is explained at the [end of this chapter](#implicit-arguments).

Given that every expression has a type, it is natural to ask: what type does `Type` itself have?

```go
#check Type    // Type : Type(1)
#check Type(1) // Type(1) : Type(2)
#check Type(2) // Type(2) : Type(3)
#check Type(3) // Type(3) : Type(4)
```

You have come up against one of the most subtle aspects of the type system. The underlying foundation has an infinite hierarchy of types. Think of `Type` as a universe of "small" or "ordinary" types. `Type(1)` is then a larger universe of types, which contains `Type` as an element, and `Type(2)` is an even larger universe, which contains `Type(1)` as an element. There is a `Type(n)` for every natural number `n`, and `Type` is an abbreviation for `Type(0)`.

At the bottom of the hierarchy, below `Type`, there is one more universe, `Prop`, which is the subject of the next chapter. All of them are instances of `Sort`: `Prop` is `Sort(0)`, `Type` is `Sort(1)`, and `Type(n)` is `Sort(n+1)`.

| Sort | `Prop` | `Type` | `Type(1)` |
|:---|:---|:---|:---|
| a type in it | `True` | `Bool` | `Nat -> Type` |
| a term of that type | `True.Intro` | `true` | `func(n Nat) { Bool }` |

Some operations need to be *polymorphic* over type universes. For example, `List[A]` should make sense for any type `A`, no matter which type universe `A` lives in. This explains the signature of `List`:

```go
#check List // List[u Level, A Type(u)]() Type(u)
#check Prod // Prod[u, v Level, A Type(u), B Type(v)]() Type(max(u, v))
```

Here `u` is a variable that ranges over universe levels. The output means that whenever `A` has type `Type(u)`, `List[A]` also has type `Type(u)`. To define polymorphic constants yourself, declare level parameters in brackets, first:

```go
func F[u Level](A Type(u)) Type(u) { Prod[A, A] }

#check F // F[u Level](A Type(u)) Type(u)
```

## Function Abstraction and Evaluation

A function literal, as in Go, is a function without a name:

```go
#check func(x Nat) Nat { x + 5 } // func(x Nat) { x + 5 } : Nat -> Nat
#check func(x Nat) { x + 5 }     // func(x Nat) { x + 5 } : Nat -> Nat
#check func(x) { x + 5 }         // func(x Nat) { x + 5 } : Nat -> Nat
```

The result type may be left out, and here the type of `x` can be inferred as well. You can evaluate a function literal by passing the required arguments:

```go
#eval (func(x Nat) { x + 5 })(10) // 15
```

Creating a function from another expression is a process known as *lambda abstraction*. Suppose you have a variable `x` of type `A`, and you can construct an expression `t` of type `B`. Then the expression `func(x A) { t }` is an object of type `A -> B`. Think of it as the function from `A` to `B` that maps any value `x` to the value `t`.

A function literal may have several parameters, and that is the same as one literal inside another. These three are the same expression:

```go
#check func(x Nat) { func(y Bool) { if y { x + 1 } else { x + 2 } } }
#check func(x Nat, y Bool) { if y { x + 1 } else { x + 2 } }
#check func(x, y) { if and(y, true) { x + 1 } else { x + 2 } }
```

In the last one, the types of `x` and `y` are inferred from the body.

Some common operations on functions can be described in terms of lambda abstraction:

```go
func f(n Nat) String { if n == 0 { "" } else { "many" } }

func g(s String) Bool { decide(s != "") }

#check func(x Nat) { x }       // func(x Nat) { x } : Nat -> Nat
#check func(x Nat) { true }    // func(x Nat) { Bool.true } : Nat -> Bool
#check func(x Nat) { g(f(x)) } // func(x Nat) { g(f(x)) } : Nat -> Bool
#check func(x) { g(f(x)) }     // func(x Nat) { g(f(x)) } : Nat -> Bool
```

Think about what these expressions mean. The expression `func(x Nat) { x }` denotes the identity function on `Nat`, the expression `func(x Nat) { true }` denotes the constant function that always returns `true`, and `func(x Nat) { g(f(x)) }` denotes the composition of `f` and `g`.

You can pass functions as arguments, and types too:

```go
#check func(g String -> Bool, f Nat -> String, x Nat) { g(f(x)) }

#check func(A, B, C Type, g B -> C, f A -> B, x A) { g(f(x)) }
```

The last expression denotes the function that takes three types, `A`, `B`, and `C`, and two functions, `g` from `B` to `C` and `f` from `A` to `B`, and returns the composition of `g` and `f`. Making sense of the type of this function requires an understanding of dependent function types, which are explained [below](#what-makes-dependent-type-theory-dependent).

In a function literal `func(x A) { t }`, the variable `x` is a *bound variable*: it is a placeholder, whose scope does not extend beyond the expression `t`. So `func(b B, x A) { b }` denotes the same function as `func(u B, z A) { u }`. Expressions that are the same up to a renaming of bound variables are called *alpha equivalent*, and are considered the same.

Applying a term `t` of type `A -> B` to a term `s` of type `A` yields an expression `t(s)` of type `B`:

```go
func f(n Nat) String { if n == 0 { "" } else { "many" } }

func g(s String) Bool { decide(s != "") }

#check (func(x Nat) { x })(1)    // 1 : Nat
#check (func(x Nat) { true })(1) // Bool.true : Bool
#check (func(A, B, C Type, u B -> C, v A -> B, x A) { u(v(x)) })(Nat, String, Bool, g, f, 0)
// g(f(0)) : Bool

#eval (func(x Nat) { x })(1)    // 1
#eval (func(x Nat) { true })(1) // true
#eval (func(A, B, C Type, u B -> C, v A -> B, x A) { u(v(x)) })(Nat, String, Bool, g, f, 0)
// false
```

The expression `(func(x Nat) { x })(1)` has type `Nat`, as expected. In fact, `#check` has already applied the function to its argument, and shows the result, `1`. This is an important feature of dependent type theory: every term has a computational behavior, and supports a notion of *normalization*. Two terms that reduce to the same value are called *definitionally equal*. The type checker considers them the same, and does its best to recognize and support these identifications. `#eval` computes with the same reduction that the kernel uses. The directive `#reduce` does too, but prints terms of any type, functions included:

```go
#reduce func(x Nat) { (func(y Nat) { Prod{y, 2 + 3} })(x) } // func(x Nat) { Prod.Mk(x, 5) }
```

## Definitions

The `func` keyword is the main way of declaring new named objects.

```go
func double(x Nat) Nat { x + x }

#eval double(3) // 6
```

`double` is a function that takes a parameter `x` of type `Nat`, and its result is `x + x`, of type `Nat`. You can think of a declaration as a kind of named function literal. The following yields the same result:

```go
func double() Nat -> Nat {
    func(x) { x + x }
}

#eval double(3) // 6
```

Parameter types and the result type of a declaration are always written out. This clarifies your intention, and Mathkick reports an error if the body does not have the stated type.

A function can take several parameters, and use other functions:

<!-- continue -->
```go
func add(x, y Nat) Nat { x + y }

#eval add(3, 2)           // 5
#eval add(double(3), 7+9) // 22
```

You can use other, more interesting expressions. You can probably guess what this function does:

```go
func greater(x, y Nat) Nat { if x > y { x } else { y } }
```

`if` is an expression, and both branches are required. The next function takes another function as its argument. It calls the given function twice, passing the output of the first call to the second:

```go
func double(x Nat) Nat { x + x }

func doTwice(f func(Nat) Nat, x Nat) Nat { f(f(x)) }

#eval doTwice(double, 2) // 8
```

To get a bit more abstract, you can also specify parameters that are types:

```go
func compose(A, B, C Type, g func(B) C, f func(A) B, x A) C { g(f(x)) }

func double(x Nat) Nat { x + x }

func square(x Nat) Nat { x * x }

#eval compose(Nat, Nat, Nat, double, square, 3) // 18
```

`compose` takes any two functions, as long as each takes one parameter, and the output type of the second, `f`, matches the input type of the first, `g`. It also takes an argument `x` of type `A`, passes it to `f`, and passes the result to `g`.

A definition does not hide its value: a defined name is definitionally equal to its body, and the type checker unfolds it when needed. Most tactics and most of the automation, however, leave a defined name as it is until you ask for it to be unfolded. If you only want another name for a type, declare an alias with `type`, which is always unfolded:

```go
type Natural = Nat

func five() Natural { 5 }
```

## Local Definitions

As in Go, `:=` introduces a local definition. A body is a list of local definitions, followed by an expression:

```go
func twiceDouble(x Nat) Nat {
    y := x + x
    y * y
}

#eval twiceDouble(2) // 16
```

`twiceDouble(x)` is definitionally equal to `(x + x) * (x + x)`. You can combine several definitions. On one line, they are separated by semicolons:

```go
func t() Nat {
    y := 2 + 2; z := y + y; z * z
}

#eval t // 64
```

The meaning of the block `a := t1; t2` is very similar to the meaning of `(func(a A) { t2 })(t1)`, but the two are not the same. In the first expression, you should think of every instance of `a` in `t2` as an abbreviation for `t1`. In the second, `a` is a variable, and the expression `func(a A) { t2 }` has to make sense independently of the value of `a`. So the local definition is a stronger means of abbreviation. As an exercise, try to understand why the definition of `foo` below type checks, but the definition of `bar` does not.

<!-- errors -->
```go
func foo() Nat -> Nat {
    A := Nat
    func(x A) { x + x }
}

func bar() Nat -> Nat { (func(A Type) { func(x A) { x + x } })(Nat) } // ERROR "cannot find an instance of Add\[A\]"
```

## Variables

Consider the following three function definitions:

```go
func compose(A, B, C Type, g func(B) C, f func(A) B, x A) C { g(f(x)) }

func doTwice(A Type, h func(A) A, x A) A { h(h(x)) }

func doThrice(A Type, h func(A) A, x A) A { h(h(h(x))) }
```

The `var` keyword makes such declarations more compact:

```go
var A, B, C Type

func compose(g func(B) C, f func(A) B, x A) C { g(f(x)) }

func doTwice(h func(A) A, x A) A { h(h(x)) }

func doThrice(h func(A) A, x A) A { h(h(h(x))) }

#check compose  // compose(A, B, C Type, g B -> C, f A -> B, x A) C
#check doTwice  // doTwice(A Type, h A -> A, x A) A
#check doThrice // doThrice(A Type, h A -> A, x A) A
```

At the top level of a file, `var` does not declare something that varies while a program runs. It declares *variables* in the mathematical sense: a declaration whose signature mentions a variable gets it as a parameter. Both groups of definitions have exactly the same effect. You can proceed as though `A`, `B`, and `C` are fixed objects when you write your definitions, and let Mathkick abstract the definitions for you.

You can declare variables of any type, not just `Type` itself. A variable must occur in the signature, not only in the body, so that a signature always shows what a declaration depends on:

<!-- errors -->
```go
var A Type
var h func(A) A
var x A

func doTwice() A { h(h(x)) } // ERROR "variable h is used only in the body"

theorem Same() h(x) == h(x) { rfl }
```

Variables are most useful for theorems, as `Same` above, whose statements mention everything they are about.

A variable stays in scope until the end of the file, and is not visible in the other files of the package.

## Namespaces and packages

Definitions are grouped in *packages*, as in Go. A package is a directory of files, and is named after the directory. Another package can use its exported names, those that start with a capital letter, after importing it:

```go
import "std/list"

#check list.Mem // list.Mem[u Level, A Type(u)](a A, xs List[A]) Prop
```

Within a package, each type has a *namespace*, which holds its constructors and methods. For example, definitions and theorems about lists are in the namespace `List`:

```go
import _ "std/list"

#check List.Nil  // List.Nil[u Level, A Type(u)]() List[A]
#check List.Cons // List.Cons[u Level, A Type(u)](head A, tail List[A]) List[A]
#check List.Length
#check List.Append
```

You add to a namespace by declaring a method, with a receiver as in Go. Unlike in Go, the type may belong to another package:

```go
func (n Nat) Twice() Nat { n + n }

#check Nat.Twice // Nat.Twice(n Nat) Nat

func five() Nat { 5 }

#eval five.Twice()    // 10
#eval Nat.Twice(five) // 10
```

The method belongs to the namespace `Nat`, and its receiver is its first parameter, so `five.Twice()` and `Nat.Twice(five)` are the same. [Chapter 6](06_interacting_with_mathkick.md#importing-packages) says more about packages.

## What makes dependent type theory dependent?

The short explanation is that types can depend on parameters. You have already seen a nice example of this: the type `List[A]` depends on the argument `A`, and this dependence is what distinguishes `List[Nat]` and `List[Bool]`. For another example, consider a type `Vec[A](n)` of vectors of elements of `A` of length `n`. This type depends on *two* parameters: the type of the elements, and the length, which is a natural number. You will see its definition in a [later chapter](07_inductive_types.md#inductive-families).

Suppose you wish to write a function `cons` that inserts a new element at the head of a list. What type should `cons` have? Such a function is *polymorphic*: you expect it to behave the same way for `Nat`, `Bool`, or an arbitrary type `A`. So it makes sense to take the type to be the first argument, so that for any type `A`, `cons(A)` is the insertion function for lists of type `A`. In other words, `cons(A)` takes an element `a` of type `A` and a list `as` of type `List[A]`, and returns a new list.

It is clear that `cons(A)` should have type `A -> List[A] -> List[A]`. But what type should `cons` have? A first guess might be `Type -> A -> List[A] -> List[A]`, but this does not make sense: `A` in this expression does not refer to anything, whereas it should refer to the argument of type `Type`. In other words, the types of the next arguments vary depending on the first argument, `A`.

```go
func cons(A Type, a A, as List[A]) List[A] { List.Cons(a, as) }

#check cons(Nat)  // cons(Nat) : Nat -> List[Nat] -> List[Nat]
#check cons(Bool) // cons(Bool) : Bool -> List[Bool] -> List[Bool]
#check cons       // cons(A Type, a A, as List[A]) List[A]
```

This is an instance of a *dependent function type*. Suppose `A` is a type and `B` has type `A -> Type`. Think of `B` as a family of types over `A`, that is, a type `B(a)` for each `a` of type `A`. In that case, the type `func(a A) B(a)` denotes the type of functions `f` with the property that, for each `a`, `f(a)` is an element of `B(a)`. In other words, the type of the value returned by `f` depends on its input.

When `B` does not depend on `a`, `func(a A) B` is no different from the type `A -> B`. Indeed, `A -> B` is just notation for `func(a A) B` when `B` does not depend on `a`.

Just as dependent function types generalize `A -> B` by allowing `B` to depend on the argument, dependent product types generalize the Cartesian product `Prod[A, B]`. They are also called *sigma* types, and written `Sigma[A, B]`, where `B` is a family of types over `A`. Its elements are pairs of an `a` of type `A` and an element of `B(a)`:

```go
func f(A Type, B func(A) Type, a A, b B(a)) Sigma[A, B] { {a, b} }

func h(x Nat) Nat { f(Bool, func(_) { Nat }, true, x).snd }

#eval h(5) // 5
```

When the type is known, as here from the result type of `f`, the name before the braces may be left out: `{a, b}` stands for `Sigma[A, B]{a, b}`.

## Implicit Arguments

Suppose we write our own operations on lists:

```go
func cons(A Type, a A, as List[A]) List[A] { List.Cons(a, as) }

func nil(A Type) List[A] { List.Nil }

func append(A Type, as, bs List[A]) List[A] {
    switch as {
    case Nil:        bs
    case Cons(a, t): Cons(a, append(A, t, bs))
    }
}

#check cons(Nat, 0, nil(Nat)) // cons(Nat, 0, nil(Nat)) : List[Nat]

func as() List[Nat] { nil(Nat) }

func bs() List[Nat] { cons(Nat, 5, nil(Nat)) }

#check append(Nat, as, bs) // append(Nat, as, bs) : List[Nat]
#check append(_, as, bs)   // append(Nat, as, bs) : List[Nat]
#check cons(_, 5, nil(_))  // cons(Nat, 5, nil(Nat)) : List[Nat]
```

(The `switch` in `append` is explained in [Chapter 7](07_inductive_types.md#inductive-types).)

Because the functions are polymorphic over types, we have to give the type `Nat` as an argument repeatedly. But this information is redundant: the argument `A` in `cons(Nat, 5, nil(Nat))` follows from the fact that the second argument, `5`, has type `Nat`. And the argument in `nil(Nat)` follows from the fact that it is passed to `cons`, which expects a `List[Nat]` in that position.

This is a central feature of dependent type theory: terms carry a lot of information, and often some of it can be inferred from the context. An underscore, `_`, tells the system to fill in the information automatically, as in the last two lines of the example.

It is still tedious, however, to type all these underscores. When an argument can generally be inferred from the context, you can declare the parameter *implicit*. As with Go's type parameters, it is written in brackets, before the others:

```go
func cons[A Type](a A, as List[A]) List[A] { List.Cons(a, as) }

func nil[A Type]() List[A] { List.Nil }

#check cons(0, nil) // cons(0, nil) : List[Nat]
```

All that has changed are the brackets around `A Type`. This device works for any function:

```go
func ident[u Level, A Type(u)](x A) A { x }

#check ident          // ident[u Level, A Type(u)](x A) A
#check ident(1)       // ident(1) : Nat
#check ident("hello") // ident("hello") : String
```

This hides the specification of the type, making it look as though `ident` simply takes an argument of any type. The type constructors `List` and `Prod` have implicit parameters too, which is why their arguments are in brackets, though they can rarely be inferred.

Variables can also be declared as implicit:

```go
var [A Type]
var x A

func ident(x1 A) A { x1 }

#check ident          // ident[A Type](x1 A) A
#check ident(4)       // ident(4) : Nat
#check ident("hello") // ident("hello") : String
```

Mathkick has complex mechanisms for instantiating implicit arguments, and we will see that they can be used to infer function types, predicates, and even proofs. The process of instantiating these "holes" in a term is known as *elaboration*. The presence of implicit arguments means that at times there may be insufficient information to fix the meaning of an expression precisely. An expression like `ident` or `List.Nil` is said to be *polymorphic*, because it can take on different meanings in different contexts.

You can always specify the type `T` of an expression `e` by writing `T(e)`, as a conversion in Go. This instructs the elaborator to use `T` as the type of `e` when it resolves implicit arguments:

```go
func ident[A Type](x A) A { x }

#check List[Nat](List.Nil) // List.Nil : List[Nat]
#check (Nat -> Nat)(ident) // ident : Nat -> Nat
```

Numerals are overloaded, but when the type of a numeral cannot be inferred, it is assumed to be a natural number. So the first two directives below are elaborated in the same way, whereas the third interprets `2` as an integer.

```go
#check 2      // 2 : Nat
#check Nat(2) // 2 : Nat
#check Int(2) // 2 : Int
```

Sometimes, however, we have declared a parameter of a function to be implicit, but now want to provide the argument explicitly. Then we write it in brackets, as for a generic function in Go, by position or by name:

```go
func ident[A Type](x A) A { x }

#check ident[Nat]        // ident : Nat -> Nat
#check ident[A: Bool]    // ident : Bool -> Bool
#check ident[Nat](1)     // ident(1) : Nat
#check ident[Bool](true) // ident(Bool.true) : Bool
```
