# Structures and Records

We have seen that Mathkick's foundational system includes inductive types. We have, moreover, noted that it is a remarkable fact that it is possible to construct a substantial edifice of mathematics based on nothing more than the type universes, dependent function types, and inductive types; everything else follows from those. The library contains many instances of inductive types (such as `Nat`, `Prod`, and `List`), and even the logical connectives are defined using inductive types.

Recall that a non-recursive inductive type that contains only one constructor is called a *structure* or *record*. The product type is a structure, as is the dependent product type `Sigma`. In general, whenever we define a structure `S`, we want *projections* that allow us to "destruct" each element of `S` and retrieve the values that are stored in its fields. The fields `fst` and `snd` of a pair are examples of such projections.

When writing programs or formalizing mathematics, it is not uncommon to define structures containing many fields. A `struct` declaration provides the infrastructure to support this process. It generates all the projections, and it allows us to define new structures based on previously defined ones. Moreover, there is a convenient notation for defining elements of a given structure.

## Declaring Structures

A `struct` declaration is essentially a "front end" for defining inductive data types. It lists the fields and their types, as in Go. Here is an example:

```go
type Point[A Type] struct {
    x, y A
}

#check Point    // Point[A Type]() Type
#check Point.Mk // Point.Mk[A Type](x, y A) Point[A]
#check Point.Rec
```

The declaration introduces the type `Point[A]`, its constructor `Point.Mk`, and its eliminators. Values of the type are written `Point[A]{a, b}`, which stands for `Point.Mk(a, b)`, and the fields of a point `p` are accessed as `p.x` and `p.y`.

Here are some simple theorems and expressions that use the generated constructions:

<!-- continue -->
```go
#eval Point[Nat]{10, 20}.x // 10
#eval Point[Nat]{10, 20}.y // 20

theorem XMk[A Type](a, b A) Point{a, b}.x == a { rfl }
theorem YMk[A Type](a, b A) Point{a, b}.y == b { rfl }

func P() Point[Nat] { {10, 20} }

#check P.x // P.x : Nat
#eval P.x  // 10
```

As the function `P` shows, the type can be omitted when it is known from the context.

A structure is determined by its fields. If `p` is a point, then `Point{p.x, p.y}` and `p` are definitionally equal:

<!-- continue -->
```go
theorem Eta[A Type](p Point[A]) Point{p.x, p.y} == p { rfl }
```

The dot notation is convenient not just for accessing the fields of a record, but also for applying methods. Recall that a method is a function with a receiver, and lives in the namespace of the receiver's type. If `p` has type `Point[Nat]`, the expression `p.Add(q)` is interpreted as `Point.Add(p, q)`.

```go
type Point[A Type] struct {
    x, y A
}

func (p Point[Nat]) Add(q Point[Nat]) Point[Nat] { {p.x + q.x, p.y + q.y} }

func (p Point[Nat]) Smul(n Nat) Point[Nat] { {n * p.x, n * p.y} }

func P() Point[Nat] { {1, 2} }
func Q() Point[Nat] { {3, 4} }

#eval P.Add(Q)  // Point.Mk(4, 6)
#eval P.Smul(3) // Point.Mk(3, 6)

theorem SmulMethod(p Point[Nat]) p.Smul(3) == Point.Smul(p, 3) { rfl }
```

In the next chapter, you will learn how to define a function like `Add` so that it works generically for elements of `Point[A]` rather than just `Point[Nat]`, assuming `A` has an associated addition operation.

The library uses methods in the same way. For example, `xs.Map(f)` applies a function to every element of a list:

```go
import _ "std/list"

#eval List[Nat]{1, 2, 3}.Map(func(x Nat) { x * x }) // {1, 4, 9}
```

## Objects

We have been listing the values of all fields to create elements of a structure type. For structures containing many fields, this is often inconvenient, because we have to remember the order in which the fields were defined. As in Go, you can therefore give the names of the fields. The order of named fields does not matter, so all the expressions below define the same point.

```go
type Point[A Type] struct {
    x, y A
}

#check Point[Nat]{10, 20}       // Point.Mk(10, 20) : Point[Nat]
#check Point[Nat]{x: 10, y: 20} // Point.Mk(10, 20) : Point[Nat]
#check Point[Nat]{y: 20, x: 10} // Point.Mk(10, 20) : Point[Nat]

func P() Point[Nat] { {y: 20, x: 10} }
```

Unlike in Go, you have to give a value to every field: a type may have no "zero" value, or the field may be a proof. If a field is missing, that is an error:

<!-- errors -->
```go
type Point[A Type] struct {
    x, y A
}

func P() Point[Nat] { {x: 10} } // ERROR "missing field y in Point\[Nat\]"
```

*Record update* is another common operation, which amounts to creating a new record by modifying the value of one or more fields in an old one. There is no special notation for it. You write a new record, and copy the other fields:

```go
type Point[A Type] struct {
    x, y A
}

func P() Point[Nat] { {x: 1, y: 2} }

#eval Point{x: P.x, y: 3} // Point.Mk(1, 3)
#eval Point{x: 4, y: P.y} // Point.Mk(4, 2)
```

If you update a field often, define a method for it:

<!-- continue -->
```go
func (p Point[A]) WithX[A Type](x A) Point[A] { {x, p.y} }

#eval P.WithX(4) // Point.Mk(4, 2)
```

The fields of a structure can depend on earlier ones. In particular, a field can be a proof about the others. This is how we define a type whose elements satisfy a condition:

```go
type Interval struct {
    low, high Nat
    valid     low <= high
}

func (i Interval) Size() Nat { i.high - i.low }

func Teens() Interval { {13, 19, proof { decide }} }

#eval Teens.Size() // 6

theorem LowAddSize(i Interval) i.low + i.Size() == i.high {
    h := i.valid
    unfold Interval.Size
    omega
}
```

## Inheritance

We can *extend* existing structures by adding new fields. This feature allows us to simulate a form of *inheritance*. As in Go, a structure is *embedded* by writing its type without a field name:

```go
type Point[A Type] struct {
    x, y A
}

type Color inductive {
    Red
    Green
    Blue
}

type ColorPoint[A Type] struct {
    Point[A]
    c Color
}

func Cp() ColorPoint[Nat] { {Point: {1, 2}, c: Color.Red} }

#eval Cp.x     // 1
#eval Cp.Point // Point.Mk(1, 2)
```

The embedded structure is a field, named after its type. Its own fields are *promoted*: we can write `Cp.x` for `Cp.Point.x`.

In the next example, we define a structure using multiple inheritance, and then define an object using objects of the embedded structures. The last field is a proof about an inherited one.

```go
type Point3[A Type] struct {
    x, y, z A
}

type RGBValue struct {
    red, green, blue Nat
}

type RedGreenPoint[A Type] struct {
    Point3[A]
    RGBValue
    noBlue blue == 0
}

func P() Point3[Nat] { {10, 10, 20} }

func Rgp() RedGreenPoint[Nat] {
    {Point3: P, RGBValue: {200, 40, 0}, noBlue: Eq.Refl}
}

theorem RgpX() Rgp.x == 10 { rfl }
theorem RgpRed() Rgp.red == 200 { rfl }
```

If two embedded structures have a common ancestor, its fields are stored only once. This matters for algebraic structures, where, for example, a ring is both a monoid under multiplication and a group under addition. Such structures are usually declared as an `interface`, which is the subject of the next chapter.
