# Type Classes

Type classes were introduced as a principled way of enabling ad-hoc polymorphism in functional programming languages. We first observe that it would be easy to implement an ad-hoc polymorphic function (such as addition) if the function simply took the type-specific implementation of addition as an argument and then called that implementation on the remaining arguments. For example, suppose we declare a structure to hold implementations of addition, and use it to double a value:

```go
type Plus[A Type] struct {
    plus func(a, b A) A
}

func Double[A Type](s Plus[A], x A) A { s.plus(x, x) }

#eval Double(Plus[Nat]{plus: Nat.Add}, 10) // 20
#eval Double(Plus[Nat]{plus: Nat.Mul}, 10) // 100
#eval Double(Plus[Int]{plus: Int.Add}, 10) // 20
```

Of course, it would be highly cumbersome for users to manually pass the implementations around in this way. Indeed, it would defeat most of the potential benefits of ad-hoc polymorphism.

The main idea behind type classes is to make arguments such as `Plus[A]` implicit, and to use a database of user-defined *instances* to synthesize the desired arguments automatically, through a process known as *instance resolution*. In Mathkick, a type class is an `interface`. Its members are written like the methods of an interface in Go:

```go
type Plus[A Type] interface {
    plus(a, b A) A
}

#check plus // plus[A Type, inst Plus[A]](a, b A) A

instance PlusNat Plus[Nat] {plus: Nat.Add}

instance PlusInt Plus[Int] {plus: Int.Add}

#eval plus(2, 3) // 5
```

Each member of the interface becomes a function of the package. The second bracket parameter of `plus` has an interface as its type, which means that it is *instance implicit*, that is, that it should be synthesized using instance resolution. An `instance` declaration has a name, a type, and the values of the members.

The call `plus(2, 3)` triggers instance resolution with the goal of `Plus[Nat]`, and the resolution finds the instance `PlusNat`. We can now reimplement `Double` using an instance implicit parameter:

<!-- continue -->
```go
func Double[A Type, _ Plus[A]](x A) A { plus(x, x) }

#eval Double(10)      // 20
#eval Double(Int(10)) // 20
```

As with type constraints in Go, there is a shorter way to write this: `[A Plus]` stands for `[A Type, _ Plus[A]]`.

A type does not satisfy an interface by having the right methods, as it does in Go. The instance has to be declared. One reason is that an interface can also have laws, whose proofs have to be given:

<!-- continue -->
```go
type PlusZero[A Type] interface {
    Plus[A]
    zero     A
    plusZero forall(a A) plus(a, zero) == a
}

instance PlusZeroNat PlusZero[Nat] {Plus: PlusNat, zero: 0, plusZero: Nat.AddZero}

theorem PlusZeroTwice[A PlusZero](a A) plus(plus(a, zero), zero) == a {
    rewrite plusZero, plusZero
}
```

An interface can embed another one, as a structure can. An instance of `PlusZero[A]` provides an instance of `Plus[A]` as well.

In general, instances may depend on other instances in complicated ways. For example, you can declare an instance stating that if `A` has addition, then `List[A]` has addition:

<!-- continue -->
```go
func ZipWith[A Type](f func(a, b A) A, xs, ys List[A]) List[A] {
    switch xs, ys {
    case Cons(a, s), Cons(b, t): Cons(f(a, b), ZipWith(f, s, t))
    default:                     Nil
    }
}

instance PlusList[A Plus] Plus[List[A]] {plus: func(xs, ys List[A]) { ZipWith(plus, xs, ys) }}

#eval plus(List[Nat]{1, 2}, {3, 4}) // {4, 6}
```

The operators work in just this way. The prelude declares an interface `Add` with a member `add`, and `a + b` means `add(a, b)`. So an instance of `Add` for your type lets you use `+`. The operators `-`, `*`, `/`, `%`, `^`, `<`, and `<=` have the interfaces `Sub`, `Mul`, `Div`, `Mod`, `Pow`, `LT`, and `LE`.

```go
type Point[A Type] struct {
    x, y A
}

instance AddPoint[A Add] Add[Point[A]] {
    add: func(p, q Point[A]) { Point{p.x + q.x, p.y + q.y} },
}

#eval Point[Nat]{1, 2} + {3, 4} // Point.Mk(4, 6)
```

The example above demonstrates how type classes are used to overload notation. Now, we explore another application. We often need an arbitrary element of a given type. Recall that types may not have any elements. It often happens that we would like a definition to return an arbitrary element in a "corner case." For example, we may like a function `Head(xs)` to return an element of `A` when `xs` is of type `List[A]`, even if `xs` is empty. Similarly, many theorems hold under the additional assumption that a type is not empty. For example, `exists(x A) x == x` is true only if `A` is not empty. The prelude defines a type class `Inhabited` for this purpose, which has a single member, the "default" element of the type:

```go
type MyInhabited[A Type] interface {
    MyDefault A
}

instance InhabitedBool MyInhabited[Bool] {MyDefault: true}

instance InhabitedNat MyInhabited[Nat] {MyDefault: 0}

#eval Nat(MyDefault)  // 0
#eval Bool(MyDefault) // true
```

Note that `MyDefault` doesn't have any explicit arguments. Which instance is meant depends on the expected type, here given by a conversion.

## Chaining Instances

If that were the extent of type class inference, it would not be all that impressive; it would be simply a mechanism of storing a list of instances for the elaborator to find in a lookup table. What makes type class inference powerful is that one can *chain* instances. That is, an instance declaration can in turn depend on an instance of a type class. This causes class inference to chain through instances recursively, backtracking when necessary, in a Prolog-like search.

For example, the following declaration shows that if two types `A` and `B` are inhabited, then so is their product. With this added to the earlier instances, Mathkick can infer, for example, a default element of `Prod[Nat, Bool]`. Similarly, we can inhabit function types with suitable constant functions:

<!-- continue -->
```go
instance InhabitedProd[A, B MyInhabited] MyInhabited[Prod[A, B]] {MyDefault: {MyDefault, MyDefault}}

#eval Prod[Nat, Bool](MyDefault) // Prod.Mk(0, true)

instance InhabitedFunc[A Type, B MyInhabited] MyInhabited[A -> B] {MyDefault: func(_ A) { MyDefault }}
```

As an exercise, try defining default instances for other types, such as `List` and `Sum` types.

For the class `Inhabited` of the prelude, and for decidable equality, which is described below, you do not need to write the instances of your own types. The attribute `@derive` generates them:

```go
@derive(Inhabited, DecidableEq)
type Shape inductive {
    Circle(radius Nat)
    Rectangle(width, height Nat)
}

#eval Shape(Inhabited.Default)                         // Shape.Circle(0)
#eval decide(Shape.Circle(1) == Shape.Rectangle(1, 1)) // false
```

## Numerals

Numerals are polymorphic. You can use a numeral (such as `2`) to denote an element of any type that implements the type class `OfNat`. Its member `ofNat` converts a natural number to the type.

```go
type Rational struct {
    num Int
    den Nat
    inv den != 0
}

instance RationalOfNat OfNat[Rational] {
    ofNat: func(n Nat) { Rational{num: Int(n), den: 1, inv: proof { decide }} },
}

func Two() Rational { 2 }

#eval Two.num // 2
#check 2      // 2 : Nat
```

If the expected type is not known, a numeral is a `Nat`. The negative number `-2` also needs an instance of the class `Neg`.

## Classes with Several Parameters

A type class can have several parameters. In the following example, we use this to define a *heterogeneous* polymorphic multiplication, whose arguments and result can have different types.

```go
import _ "std/list"

type HMul[A, B, C Type] interface {
    hMul(a A, b B) C
}

instance HMulNat HMul[Nat, Nat, Nat] {hMul: Nat.Mul}

instance HMulList[A, B, C Type, _ HMul[A, B, C]] HMul[A, List[B], List[C]] {
    hMul: func(a A, bs List[B]) { bs.Map(func(b B) { hMul(a, b) }) },
}

#eval hMul(4, 3)                               // 12
#eval hMul(4, List[Nat]{2, 3, 4})              // {8, 12, 16}
#eval hMul(2, List[List[Nat]]{{2, 3}, {0, 4}}) // {{4, 6}, {0, 8}}
```

In a call `hMul(a, b)`, the types `A` and `B` are known from the arguments, whereas `C` is determined by the instance that is found. The second instance is chained: it multiplies every element of a list by a scalar, whenever the scalar can be multiplied by the elements. In the last `#eval`, it was used twice, on a list of lists.

Two classes of the prelude work in the same way. An instance of `Index[C, I, E]` gives a meaning to the notation `c[i]`, where `C` is the type of the collection, `I` the type of the index, and `E` the type of the element. And an instance of `Trans` tells which relation we obtain when we chain two relations in a [calculational proof](04_quantifiers_and_equality.md#calculational-proofs).

```go
type Triple struct {
    a, b, c Nat
}

instance TripleIndex Index[Triple, Nat, Nat] {
    index: func(t Triple, i Nat) {
        switch i {
        case 0:  t.a
        case 1:  t.b
        default: t.c
        }
    },
}

#eval Triple{7, 8, 9}[1] // 8
```

## Named Instances

Instances have names, and an instance is an ordinary value of a structure type. So you can refer to it, and pass it explicitly, as a named argument. This is useful for a type that has several reasonable instances, such as the natural numbers with addition, and with multiplication:

```go
type Monoid[A Type] interface {
    op(a, b A) A
    one   A
    opOne forall(a A) op(a, one) == a
}

instance NatMul Monoid[Nat] {op: Nat.Mul, one: 1, opOne: Nat.MulOne}

// An ordinary function, which is not used by resolution.
func NatAdd() Monoid[Nat] { {op: Nat.Add, one: 0, opOne: Nat.AddZero} }

func Fold[A Type, m Monoid[A]](xs List[A]) A {
    switch xs {
    case Nil:        one
    case Cons(a, t): op(a, Fold(t))
    }
}

#eval Fold(List[Nat]{2, 3, 4})            // 24
#eval Fold[m: NatAdd](List[Nat]{2, 3, 4}) // 9
```

An instance has effect in the whole package, and in every package that imports it, directly or not. If you do not want that, declare a function instead, such as `NatAdd` above, and pass it where you need it.

## Decidable Propositions

Let us consider another example of a type class defined in the prelude, namely the type class of `Decidable` propositions. Roughly speaking, a proposition is said to be decidable if we can decide whether it is true or false. The distinction is only useful in constructive mathematics; classically, every proposition is decidable. But if we use the classical principle, say, to define a function by cases, that function cannot be evaluated. Algorithmically speaking, the `Decidable` type class can be used to infer a procedure that effectively determines whether or not the proposition is true. As a result, the type class supports such computational definitions when they are possible while at the same time allowing a smooth transition to the use of classical definitions and classical reasoning.

In the prelude, `Decidable` is defined as an inductive type with two constructors. The attribute `@class` makes it a type class:

```go
@class
type MyDecidable[p Prop] inductive {
    IsFalse(h !p)
    IsTrue(h p)
}
```

Logically speaking, having an element of `Decidable[p]` is stronger than having a proof of `p || !p`; it enables us to define values of an arbitrary type depending on the truth value of `p`. For example, for the expression `if p { a } else { b }` to make sense, we need to know that `p` is decidable. That expression is syntactic sugar for a call of the function `Ite`, which splits on the instance:

<!-- continue -->
```go
func MyIte[A Type](c Prop, d MyDecidable[c], t, e A) A {
    switch d {
    case IsTrue(_):  t
    case IsFalse(_): e
    }
}
```

There is also a variant, the dependent if-then-else expression, written `if h := c { t } else { e }`. In the first branch, `h` is a proof of `c`, and in the second branch, `h` is a proof of `!c`.

Without classical logic, we cannot prove that every proposition is decidable. But we can prove that *certain* propositions are decidable. For example, we can prove the decidability of basic operations like equality and comparisons on the natural numbers and the integers. Moreover, decidability is preserved under propositional connectives. Thus we can carry out definitions by cases on decidable predicates on the natural numbers:

```go
func Step(a, b, x Nat) Nat {
    if x < a || x > b { 0 } else { 1 }
}

#eval Step(2, 5, 1) // 0
#eval Step(2, 5, 3) // 1
```

The elaborator has inferred the decidability of the proposition `x < a || x > b`, simply by applying appropriate instances.

With the classical axioms, we can prove that every proposition is decidable. If you import the package `std/classical`, every proposition has an instance of `Decidable`, and `if` takes any condition. In [Axioms and Computation](11_axioms_and_computation.md#axioms-and-computation), we will see that functions defined in this way cannot be evaluated. Thus, the instance has the lowest priority, `@priority(0)`. This guarantees that Mathkick will favor other instances and fall back on this one only after other attempts to infer decidability have failed.

```go
import _ "std/classical"

func Same[A Type](x, y A) Nat {
    if x == y { 1 } else { 0 }
}
```

The `Decidable` type class also provides a bit of small-scale automation for proving theorems. The tactic `decide` uses the instance to solve simple goals, and the function `decide` uses it to compute the corresponding `Bool`.

```go
theorem Or1() 10 < 5 || 1 > 0 { decide }

theorem And1() !(True && False) { decide }

theorem Mul1() 10 * 20 == 200 { decide }

#eval decide(10 * 20 == 200) // true
#check OfDecideEqTrue
```

They work as follows. The expression `decide(p)` tries to infer a decision procedure for `p`, and, if it is successful, evaluates to either `true` or `false`. In particular, if `p` is a true closed expression, `decide(p)` will reduce definitionally to `true`. The tactic `decide` puts it all together to prove a target `p`. It will succeed any time the inferred decision procedure for `p` has enough information to evaluate, definitionally, to the `IsTrue` case.

## Managing Type Class Inference

If you want to know which instance Mathkick finds, you can ask for a value of the class, by using a member. If there is no instance, the error message shows what was searched for:

<!-- errors -->
```go
type Point struct {
    x, y Nat
}

func Double(p Point) Point { p + p } // ERROR "cannot find an instance of Add\[Point\]"
```

The remedy is usually to declare the missing instance.

Sometimes Mathkick can't find an instance because the class is buried under a definition. For example, a function `Set(A)` may be defined as `A -> Prop`, and although there is an instance of `Inhabited` for function types, there is none for `Set(A)`. We can declare one explicitly:

```go
func Set(A Type) Type { A -> Prop }

instance SetInhabited[A Type] Inhabited[Set(A)] {Default: func(_ A) { False }}

func Empty() Set(Nat) { Inhabited.Default }
```

As noted above, the instances in a given context represent a Prolog-like program, which gives rise to a backtracking search. If several instances match, the following rules decide which one is tried first:

1. An instance parameter of the current declaration comes before all declared instances.
2. An instance with a higher *priority* comes first. The default priority is 100, and the attribute `@priority(n)` gives another one.
3. A more specific instance comes first. For example, an instance for `List[Nat]` is preferred to one for all `List[A]`.
4. An instance of the current package comes before those of imported packages.

If these rules do not decide between two instances of a package, that is an error, and you have to give one of them a priority:

```go
type Foo interface {
    a, b Nat
}

@priority(110)
instance I1 Foo {a: 1, b: 1}

instance I2 Foo {a: 2, b: 2}

theorem A1() a == 1 { rfl }
```

The order of the declarations does not matter.

The search is limited to a depth of 32 instances, so it always ends.

## Coercions using Type Classes

The most basic type of coercion maps elements of one type to another. For example, a coercion from `Nat` to `Int` allows us to view any natural number `n` as an integer, `Int(n)`. But some coercions depend on parameters; for example, for any type `A`, we can view any list of type `List[A]` as a set, namely, the set of elements occurring in the list. The corresponding coercion is defined on the "family" of types `List[A]`, parameterized by `A`.

Coercions are implemented on top of type classes. We define a coercion from `A` to `B` by declaring an instance of `Coe[A, B]`. It is applied where we write the conversion `B(a)`. For example, we can define a coercion from lists to sets as follows:

```go
func Set(A Type) Type { A -> Prop }

func toSet[A Type](xs List[A]) Set(A) {
    switch xs {
    case Nil:        func(_ A) { False }
    case Cons(a, t): func(x A) { x == a || toSet(t)(x) }
    }
}

instance ListToSet[A Type] Coe[List[A], Set(A)] {coe: toSet}

func Small() Set(Nat) { Coe.coe(List[Nat]{1, 2, 3}) }

theorem TwoSmall() Small(2) { right; left; rfl }
```

Here the target type is not a name but the call `Set(Nat)`, so we apply the member `coe` of the class. For your own type with a name, you use the conversion:

```go
type Percent struct {
    value Nat
}

instance PercentToNat Coe[Percent, Nat] {coe: func(p Percent) { p.value }}

func P() Percent { {25} }

#eval Nat(P) + 1 // 26
```

Coercions are never inserted silently, so the conversion always shows where one is used.

Some structures are close to a type, or to a function. In algebra, one often says "an element of the semigroup `S`" and means an element of the carrier of `S`, and one applies a morphism as if it were a function. In Mathkick, you write the field that is meant. For example, we can define a semigroup as follows:

```go
type Semigroup struct {
    carrier  Type
    mul      func(a, b carrier) carrier
    mulAssoc forall(a, b, c carrier) mul(mul(a, b), c) == mul(a, mul(b, c))
}

instance SemigroupMul[S Semigroup] Mul[S.carrier] {mul: S.mul}

theorem (S Semigroup) Assoc(a, b, c S.carrier) (a * b) * c == a * (b*c) {
    exact S.mulAssoc(a, b, c)
}
```

In other words, a semigroup consists of a type, `carrier`, and a multiplication, `mul`, with the property that the multiplication is associative. The instance allows us to write `a * b` instead of `S.mul(a, b)` whenever `a` and `b` have type `S.carrier`; notice that Mathkick can infer `S` from the types of `a` and `b`.

Continuing the example, we can define the notion of a morphism between semigroups `S1` and `S2`. That is, a function from the carrier of `S1` to the carrier of `S2` that respects the multiplication. The field `mor` of a morphism is the underlying function:

<!-- continue -->
```go
type Morphism[S1, S2 Semigroup] struct {
    mor     func(S1.carrier) S2.carrier
    respMul forall(a, b S1.carrier) mor(a * b) == mor(a) * mor(b)
}

theorem RespMul3[S1, S2 Semigroup](f Morphism[S1, S2], a S1.carrier) f.mor(a * a * a) == f.mor(a) * f.mor(a) * f.mor(a) {
    calc {
        f.mor(a * a * a) == f.mor(a*a) * f.mor(a) : f.respMul(a*a, a)
        _ == f.mor(a) * f.mor(a) * f.mor(a)       : proof { rewrite f.respMul }
    }
}
```

Here the carrier is a field of the structure. If you do not need several structures on the same type, an interface with the type as its parameter, such as `Monoid[A]` above, is more convenient, since the instance is then found automatically.
