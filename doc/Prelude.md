# The Mathkick Prelude

The prelude is the part of the standard library that every package sees without an import: logic, numbers, lists, operators, their laws, and the lemmas that tactics use. This document lists what it holds and how to use it. It assumes the [Tutorial](Tutorial.md). The language itself is defined in [Language_Specification.md](Language_Specification.md) ("the spec"), and unfamiliar words are explained in [Terminology.md](Terminology.md). The packages that you import are in [Standard_Library.md](Standard_Library.md).

## 1. Overview

The prelude is written in Mathkick, in [`std/prelude`](../std/prelude/), on top of a few types built into the kernel.

![The files of the prelude, in layers. An arrow points to what uses the layer.](figures/prelude_map.svg)

| File | Contents | Section |
|:---|:---|:---|
| `logic.math` | propositions, connectives, equality | §2, §3 |
| `funext.math` | equality of functions | §3 |
| `data.math` | lists, characters, strings, pairs, integers | §4 |
| `classes.math` | operators, numerals, coercions, default values | §5 |
| `decidable.math` | decisions, `if`, decidable equality | §6 |
| `nat_*.math` | laws of `Nat` | §7 |
| `int_*.math` | laws of `Int` | §8 |
| `algebra.math` | semirings, rings, fields | §9 |
| `wf.math` | well-founded recursion | §10 |
| `simp.math`, `omega.math`, `ring.math`, `linarith.math` | the lemmas behind the tactics | §11 |

Three things to know:

- **Shadowing.** A package may declare a name that the prelude has. Inside the package, its own name wins.
- **Axioms.** The prelude uses no axioms, with one exception: `Funext` depends on `Quot.Sound`. The axiom `SorryAx` proves anything. It stands behind `sorry`, and the checker warns of each use.
- **Generated names.** Every inductive type `T` also has its eliminators and `NoConfusion`: `T.Rec`, `T.CasesOn`, and so on (spec §8.4). They are not listed here.

**Reading the tables.** A law is shown as a call, with what it needs ("Given") and what it proves ("States"). *simp* marks the rules that `simp` uses by default. Implicit arguments are left out.

## 2. Logic

A proposition is a type in `Prop`, and a proof is a value of it.

![Propositions as types: each logical form, and what a proof of it is.](figures/term_curry_howard.svg)

| Name | Written | Made with | Used with |
|:---|:---|:---|:---|
| `True` | `True` | `True.Intro` | |
| `False` | `False` | nothing | `contradiction`: anything follows |
| `Not` | `!a` | a function `a -> False` | a call: `h(ha)` is a proof of `False` |
| `And` | `a && b` | `And.Mk(ha, hb)` | `h.left`, `h.right` |
| `Or` | `a \|\| b` | `Or.Inl(ha)`, `Or.Inr(hb)` | `cases`, `switch` |
| `Iff` | `a <-> b` | `Iff.Mk(f, g)` | `h.mp : a -> b`, `h.mpr : b -> a` |
| `Exists` | `exists(x A) p(x)` | `Exists.Intro(w, h)` | `cases`, `switch` |
| `Nonempty` | `Nonempty[A]` | `Nonempty.Intro(x)` | `cases`, `switch` |

`Nonempty[A]` says that `A` has an element, without saying which. `Inhabited[A]` (§5) gives one.

```go
theorem Swap[p, q Prop](h p && q) q && p { exact And.Mk(h.right, h.left) }

theorem Some() exists(n Nat) n * n == 49 { exact Exists.Intro(7, Eq.Refl) }
```

Equivalence has the laws of an equivalence relation:

| Law | Given | States |
|:---|:---|:---|
| `IffRefl(p)` | | `p <-> p` |
| `h.Symm()` | `a <-> b` | `b <-> a` |
| `h1.Trans(h2)` | `a <-> b`, `b <-> c` | `a <-> c` |
| `IffOfEq(h)` | `a == b` | `a <-> b` |

More laws of the connectives are in the package `std/logic`.

## 3. Equality

`a == b` is `Eq[A, a](b)`. Its one constructor, `Eq.Refl`, proves `a == a`. Since the kernel computes, `Eq.Refl` also proves `2 + 2 == 4`. The inequality `a != b` is `!(a == b)`.

| Law | Given | States |
|:---|:---|:---|
| `h.Symm()` | `a == b` | `b == a` |
| `h1.Trans(h2)` | `a == b`, `b == c` | `a == c` |
| `NeSymm(h)` | `a != b` | `b != a` |
| `CongrArg(f, h)` | `a == b` | `f(a) == f(b)` |
| `Funext(h)` | `forall(x A) f(x) == g(x)` | `f == g` |

- **`CongrArg`** applies a function to both sides of an equation.
- **`Funext`** makes functions equal when they agree everywhere. The tactic `funext` applies it.

```go
theorem Flip(a, b, c Nat, h1 b == a, h2 b == c) a == c { exact h1.Symm().Trans(h2) }

theorem Twice(f func(n Nat) Nat, a, b Nat, h a == b) f(a) == f(b) { exact CongrArg(f, h) }
```

**Between types.** These are for dependent types, and you rarely write them yourself:

| Name | Meaning |
|:---|:---|
| `Cast(h, x)` | `x : X` as a value of `Y`, given `h : X == Y` |
| `HEq[A, a](B, b)` | `a` and `b` are equal, though their types may look different; made with `HEq.Refl` |
| `h.ToEq()` | `a == b`, from an `HEq` at one type |
| `HEqCast(h)` | `Cast(e, x) == y`, from an `HEq` of `x` and `y` |

More on equality is in the package `std/eq`.

## 4. Data

### 4.1 Booleans

`Bool` has the values `false` and `true`. A `Bool` is data that a function can return, while a `Prop` is a statement to prove. Where a proposition is expected, `b` means `b == true`.

| Function | Result |
|:---|:---|
| `not(b)`, `and(a, b)`, `or(a, b)` | the usual operations; also written `~b`, `a & b`, `a \| b` |
| `decide(p)` | `true` if `p` holds, else `false` (§6) |

The operators `!`, `&&`, `||` make propositions, not Booleans.

| Law | Given | States |
|:---|:---|:---|
| `x.AndTrue()` | | `and(x, true) == x` *simp* |
| `x.TrueAnd()` | | `and(true, x) == x` *simp* |
| `x.AndFalse()` | | `and(x, false) == false` *simp* |
| `x.FalseAnd()` | | `and(false, x) == false` *simp* |
| `x.OrTrue()` | | `or(x, true) == true` *simp* |
| `x.TrueOr()` | | `or(true, x) == true` *simp* |
| `x.OrFalse()` | | `or(x, false) == x` *simp* |
| `x.FalseOr()` | | `or(false, x) == x` *simp* |
| `x.NotNot()` | | `not(not(x)) == x` *simp* |
| `b.EqFalseOfNe(h)` | `!(b == true)` | `b == false` |
| `x.AndEqTrue(y, h)` | `and(x, y) == true` | `x == true && y == true` |
| `FalseNeTrue(h)` | `Bool.false == true` | `False` |

### 4.2 Natural numbers

`Nat` has the constructors `Zero` and `Succ(n)`. The type and the functions of the first table are built into the kernel, which computes them on literals of any size.

| Function | Operator | Note |
|:---|:---|:---|
| `Nat.Add`, `Nat.Mul`, `Nat.Pow` | `+`, `*`, `^` | recursive in the second argument |
| `Nat.Sub` | `-` | stops at zero: `2 - 5` is `0` |
| `Nat.Div`, `Nat.Mod` | `/`, `%` | `n / 0` is `0`, and `n % 0` is `n` |
| `Nat.Pred` | | the number before; `0` for `0` |
| `Nat.Beq`, `Nat.Ble` | | `==` and `<=` as a `Bool` |
| `Nat.DivAux`, `Nat.ModAux` | | the loops of `/` and `%`; the first argument bounds the steps |

The order is defined by `Ble`: `a <= b` is `Nat.Ble(a, b) == true`, and `a < b` is `a + 1 <= b`. The prelude adds:

| Function | Result |
|:---|:---|
| `a.Max(b)`, `a.Min(b)` | the larger and the smaller number |
| `a.Lt(b)` | `a < b`, as a function, to pass as a relation |

```go
#eval 2 - 5         // 0
#eval 17 / 5        // 3
#eval 17 % 5        // 2
#eval Nat.Max(3, 8) // 8
```

### 4.3 Integers

`Int` has two constructors, so each integer has exactly one form.

![The constructors of Int on the number line.](figures/prelude_int.svg)

| Function | Operator | Note |
|:---|:---|:---|
| `Int.Add`, `Int.Sub`, `Int.Mul`, `Int.Neg` | `+`, `-`, `*`, unary `-` | `-` does not stop at zero |
| `Int.Pow` | `^` | the exponent is a `Nat` |
| `Int.Le`, `Int.Lt` | `<=`, `<` | `a <= b` is `NonNeg(b - a)`; `a < b` is `a + 1 <= b` |
| `NonNeg(a)` | | the proposition that `a` is some `OfNat(n)`; made with `NonNeg.Mk(n)` |
| `NegOfNat(n)` | | `-n`, for a natural `n` |
| `SubNatNat(m, n)` | | `m - n` as an integer, for naturals `m` and `n` |

`Int(n)` converts a `Nat`. The prelude defines no `/` or `%` on `Int`.

```go
#eval Int(3) - Int(5) // -2
```

### 4.4 Lists, characters, and strings

| Type | Form | Note |
|:---|:---|:---|
| `List[A]` | `Nil`, `Cons(head, tail)` | also written `{1, 2, 3}` |
| `Char` | `OfNat(val)` | a character, by its code point: `'a'` |
| `String` | a struct with the field `data List[Char]` | string literals: `"abc"` |

Only the types are here, since literals and tactics need them. Functions such as `Length`, `Append`, and `Map` are in `std/list` and `std/strings`.

### 4.5 Pairs and other containers

| Type | Holds | Use |
|:---|:---|:---|
| `Prod[A, B]` | `fst A`, `snd B` | pairs: `Prod.Mk(1, true)`, or `{1, true}` where the type is known |
| `Sigma[A, B]` | `fst A`, `snd B(fst)` | pairs where the second type depends on the first value |
| `PSigma[X, Y]` | `fst X`, `snd Y(fst)` | `Sigma`, also for propositions |
| `PSum[X, Y]` | `Inl(a)` or `Inr(b)` | one of two, also for propositions |
| `PProd[A, B]` | `fst A`, `snd B` | `Prod`, also for propositions |
| `PUnit` | nothing | a type with one value |
| `ULift[A]` | `down A` | `A`, moved to a higher universe |

The compiler of recursion uses the types with `P`. In your own code, use `Prod` and `Sigma`, or a struct with named fields. `std/sum` has the everyday sum type.

### 4.6 Quotients

`Quot(r)` is a type `A` in which values related by `r` count as equal. It is built into the kernel.

| Name | Meaning |
|:---|:---|
| `Quot.Mk(r, a)` | the class of `a` |
| `Quot.Sound(h)` | the axiom: `r(a, b)` gives `Quot.Mk(r, a) == Quot.Mk(r, b)` |
| `Quot.Lift(f, h, q)` | applies `f` to a class; `h` proves that `f` gives related values the same result |
| `Quot.Ind(h, q)` | proves a property of every class from a proof for each `Quot.Mk(r, a)` |

## 5. Operators and classes

An operator is a method of an `interface`. To give your type an operator, declare an instance.

| Operator | Class | Method | Instances here |
|:---|:---|:---|:---|
| `a + b` | `Add` | `add` | `Nat`, `Int` |
| `a - b` | `Sub` | `sub` | `Nat`, `Int` |
| `a * b` | `Mul` | `mul` | `Nat`, `Int` |
| `a / b` | `Div` | `div` | `Nat` |
| `a % b` | `Mod` | `mod` | `Nat` |
| `a ^ n` | `Pow` | `pow` | `Nat`, `Int` |
| `-a` | `Neg` | `neg` | `Int` |
| `a < b`, `a > b` | `LT` | `lt` | `Nat`, `Int` |
| `a <= b`, `a >= b` | `LE` | `le` | `Nat`, `Int` |
| `0`, `1`, `2`, … | `OfNat` | `ofNat` | `Nat`, `Int` |
| `a & b` | `BitAnd` | `bitAnd` | `Bool` |
| `a \| b` | `BitOr` | `bitOr` | `Bool` |
| `a ~ b` | `BitXor` | `bitXor` | `Bool` |
| `~a` | `Complement` | `complement` | `Bool` |
| `a << n` | `ShiftLeft` | `shiftLeft` | none |
| `a >> n` | `ShiftRight` | `shiftRight` | none |
| `c[i]` | `Index` | `index` | none |

```go
type Vec2 struct {
    X, Y Int
}

instance Vec2Add Add[Vec2] {add: func(a, b Vec2) { Vec2{a.X + b.X, a.Y + b.Y} }}

theorem AddX(a, b Vec2) (a + b).X == a.X + b.X { rfl }
```

Other classes:

| Class | Members | What it gives |
|:---|:---|:---|
| `Coe[A, B]` | `coe` | the conversion `B(a)`; here from `Nat` to `Int` |
| `Inhabited[A]` | `Default` | a default value |
| `Trans[A, r, s, t]` | `trans` | chaining in `calc`: `r(a, b)` and `s(b, c)` give `t(a, c)` |
| `Decidable[p]`, `DecidableEq[A]` | | decisions (§6) |
| `WellFoundedRelation[A]` | `rel`, `wf` | measures of `decreasing` (§10) |

- **`Inhabited`** has instances for `Nat`, `Int`, `Bool`, `Char`, `String`, `List[A]`, `Prod[A, B]`, functions, `Prop`, and `True`. `@derive(Inhabited)` makes one for your type.
- **`Trans`** chains `==` with any relation, and `<` and `<=` with each other, on `Nat` and `Int`.

```go
theorem Chain(a, b, c, d Nat, h1 a < b, h2 b <= c, h3 c == d) a < d {
    calc {
        a < b  : h1
        _ <= c : h2
        _ == d : h3
    }
}
```

**Names of instances.** You seldom need them, but messages show them. Operator instances are named by type and class, as `NatAdd` and `IntLE`; the full list is in §12.

## 6. Decisions

`Decidable[p]` says that `p` can be decided. It is an answer with a proof: `IsTrue(h)` with `h : p`, or `IsFalse(h)` with `h : !p`. `if`, `decide(p)`, and the tactic `decide` need it.

| Name | Meaning |
|:---|:---|
| `decide(p)` | the decision as a `Bool` |
| `Ite(c, d, t, e)` | what `if c { t } else { e }` means; `d` decides `c` |
| `Dite(c, d, t, e)` | what `if h := c { … } else { … }` means; the branches get the proof `h` |
| `DecidableEq[A]` | the class of types whose equality is decidable; its method is `decEq(a, b)` |
| `DecOfBool(b)` | decides `p` by a `Bool`, given what `true` and `false` mean for `p` |
| `DecOfIff(h)` | decides `p` by deciding an equivalent `q` |

**What is decidable:**

| Proposition | When |
|:---|:---|
| `a == b` | the type is `Nat`, `Int`, `Bool`, `Char`, `String`, or `List` or `Prod` of such types, or has a `DecidableEq` |
| `a < b`, `a <= b` | on `Nat` and `Int` |
| `b == true` | always |
| `!p`, `p && q`, `p \|\| q`, `p <-> q` | the parts are |
| `True`, `False` | always |

A struct gets `DecidableEq` by itself if its fields have it. For an inductive type, write `@derive(DecidableEq)`.

```go
func clamp(n Nat) Nat { if n < 10 { n } else { 10 } }

#eval clamp(42) // 10

theorem Small() 3 < 5 && !(2 == 7) { decide }
```

**Laws of `if`.** `simp` uses the marked ones when it can prove or refute the condition.

| Law | Given | States |
|:---|:---|:---|
| `IfPos(h, t, e, hc)` | `c` | `Ite(c, h, t, e) == t` *simp* |
| `IfNeg(h, t, e, hn)` | `Not(c)` | `Ite(c, h, t, e) == e` *simp* |
| `IteSame(h, t)` | | `Ite(c, h, t, t) == t` *simp* |
| `IteCases(P, h, t, e, ht, he)` | `c -> P(t)`, `Not(c) -> P(e)` | `P(Ite(c, h, t, e))` |
| `DitePos(h, t, e, hc)` | `c` | `Dite(c, h, t, e) == t(hc)` *simp* |
| `DiteNeg(h, t, e, hn)` | `Not(c)` | `Dite(c, h, t, e) == e(hn)` *simp* |

**From a decision to a proof.** Here `p` must be decidable. For any `p`, `std/classical` has proof by contradiction, with an axiom.

| Law | Given | States |
|:---|:---|:---|
| `OfDecideEqTrue(h)` | | `decide[p](h) == true -> p` |
| `OfDecideEqFalse(h)` | | `decide[p](h) == false -> !p` |
| `DecideTrue(h)` | `decide(p) == true` | `p` |
| `ByContra(h)` | `!p -> False` | `p` |

The functions behind the instances are `DecNonNeg`, `DecEqInt`, `DecEqBool`, `DecEqChar`, `DecEqList`, `DecEqString`, and `DecEqProd`. Their proofs use:

| Law | Given | States |
|:---|:---|:---|
| `NotNonNegNegSucc(n, h)` | `NonNeg(Int.NegSucc(n))` | `False` |
| `OfNatInj(m, n, h)` | `Int.OfNat(m) == Int.OfNat(n)` | `m == n` |
| `NegSuccInj(m, n, h)` | `Int.NegSucc(m) == Int.NegSucc(n)` | `m == n` |
| `ConsIff(x, y, s, t)` | | `List.Cons(x, s) == List.Cons(y, t) <-> x == y && s == t` |

## 7. Laws of Nat

Laws are methods: `n.AddComm(m)`, or `Nat.AddComm(n, m)`. For linear facts, try `omega` before looking for a law, and for equations with products, `ring`.

```go
theorem ByLaw(a, b Nat) a + b == b + a { exact a.AddComm(b) }

theorem ByRewrite(a, b, c Nat) a*(b+c) == a*c + a*b {
    rewrite a.LeftDistrib(b, c), (a * b).AddComm(a * c)
}

theorem ByTactic(a, b Nat, h a < b) 2*a + 1 < 2*b { omega }
```

### 7.1 Addition

| Law | Given | States |
|:---|:---|:---|
| `n.AddZero()` | | `n + 0 == n` *simp* |
| `n.ZeroAdd()` | | `0 + n == n` *simp* |
| `n.AddComm(m)` | | `n + m == m + n` |
| `n.AddAssoc(m, k)` | | `n + m + k == n + (m+k)` |
| `n.AddLeftComm(m, k)` | | `n + (m+k) == m + (n+k)` |
| `n.AddRightComm(m, k)` | | `n + m + k == n + k + m` |
| `n.AddSucc(m)` | | `n + Nat.Succ(m) == Nat.Succ(n+m)` |
| `n.SuccAdd(m)` | | `Nat.Succ(n) + m == Nat.Succ(n+m)` |
| `n.AddOne()` | | `n + 1 == Nat.Succ(n)` |
| `n.OneAdd()` | | `1 + n == Nat.Succ(n)` |
| `n.SuccInj(m, h)` | `Nat.Succ(n) == Nat.Succ(m)` | `n == m` |
| `i.CongrSucc(j, e)` | `i == j` | `i + 1 == j + 1` |
| `k.AddLeftCancel(n, m, h)` | `k + n == k + m` | `n == m` |
| `n.AddRightCancel(m, k, h)` | `n + k == m + k` | `n == m` |
| `n.AddEqZero(m, h)` | `n + m == 0` | `n == 0` |

### 7.2 Multiplication

| Law | Given | States |
|:---|:---|:---|
| `n.MulZero()` | | `n * 0 == 0` *simp* |
| `n.ZeroMul()` | | `0 * n == 0` *simp* |
| `n.MulOne()` | | `n * 1 == n` *simp* |
| `n.OneMul()` | | `1 * n == n` *simp* |
| `n.MulComm(m)` | | `n * m == m * n` |
| `n.MulAssoc(m, k)` | | `n * m * k == n * (m*k)` |
| `n.MulLeftComm(m, k)` | | `n * (m*k) == m * (n*k)` |
| `n.LeftDistrib(m, k)` | | `n*(m+k) == n*m + n*k` |
| `n.RightDistrib(m, k)` | | `(n + m)*k == n*k + m*k` |
| `n.MulSucc(m)` | | `n*Nat.Succ(m) == n*m + n` |
| `n.SuccMul(m)` | | `Nat.Succ(n)*m == n*m + m` |
| `n.MulEqZero(m, h)` | `n * m == 0` | `n == 0 \|\| m == 0` |

### 7.3 Subtraction

| Law | Given | States |
|:---|:---|:---|
| `n.SubZero()` | | `n - 0 == n` *simp* |
| `n.ZeroSub()` | | `0 - n == 0` *simp* |
| `n.SubSelf()` | | `n - n == 0` *simp* |
| `n.AddSub(m)` | | `(n + m) - m == n` |
| `n.SubAddCancel(m, h)` | `m <= n` | `n - m + m == n` |
| `n.SuccSubSucc(m)` | | `(n + 1) - (m+1) == n - m` |
| `m.SubAddRightZero(k)` | | `m - (m+k) == 0` |
| `m.SubEqZero(n, h)` | `m <= n` | `m - n == 0` |
| `n.SubLe(m)` | | `n - m <= n` |
| `m.SubLt(n, h1, h2)` | `1 <= n`, `n <= m` | `m - n < m` |

### 7.4 Order

| Law | Given | States |
|:---|:---|:---|
| `n.LeRefl()` | | `n <= n` |
| `i.LeTrans(j, k, h1, h2)` | `i <= j`, `j <= k` | `i <= k` |
| `n.LeAntisymm(m, h1, h2)` | `n <= m`, `m <= n` | `n == m` |
| `n.LeTotal(m)` | | `n <= m \|\| m <= n` |
| `n.LtIrrefl(h)` | `n < n` | `False` |
| `n.LtTrans(m, k, h1, h2)` | `n < m`, `m < k` | `n < k` |
| `n.LtOfLtOfLe(m, k, h1, h2)` | `n < m`, `m <= k` | `n < k` |
| `n.LtOfLeOfLt(m, k, h1, h2)` | `n <= m`, `m < k` | `n < k` |
| `n.LtOrGe(m)` | | `n < m \|\| m <= n` |
| `n.LeOfLt(m, h)` | `n < m` | `n <= m` |
| `n.LeOfEq(m, h)` | `n == m` | `n <= m` |
| `a.GeOfNotLe(b, h)` | `Not(a <= b)` | `b <= a` |
| `x.NatLtOfNotLe(y, h)` | `!(x <= y)` | `y < x` |
| `x.NatNeCases(y, h)` | `!(x == y)` | `x < y \|\| y < x` |

With zero and successors:

| Law | Given | States |
|:---|:---|:---|
| `n.ZeroLe()` | | `0 <= n` |
| `n.LeZero(h)` | `n <= 0` | `n == 0` |
| `n.NotSuccLeZero(h)` | `n + 1 <= 0` | `False` |
| `i.LeStep(j, h)` | `i <= j` | `i <= j + 1` |
| `n.SuccLeSucc(m, h)` | `n <= m` | `n + 1 <= m + 1` |
| `n.LeOfSuccLeSucc(m, h)` | `n + 1 <= m + 1` | `n <= m` |
| `n.LtSuccSelf()` | | `n < n + 1` |
| `i.LtSucc(j, h)` | `i < j` | `i < j + 1` |
| `i.LtSuccCases(j, h)` | `i < j + 1` | `i < j \|\| j == i` |

With addition:

| Law | Given | States |
|:---|:---|:---|
| `n.LeAddRight(m)` | | `n <= n + m` |
| `n.LeAddLeft(m)` | | `n <= m + n` |
| `k.AddLeAddLeft(n, m, h)` | `n <= m` | `k + n <= k + m` |
| `k.AddLeAddRight(n, m, h)` | `n <= m` | `n + k <= m + k` |
| `n.LeOfAddEq(k, m, h)` | `n + k == m` | `n <= m` |
| `n.ExistsOfLe(m, h)` | `n <= m` | `exists(k Nat) n + k == m` |

With `Max` and `Min`:

| Law | Given | States |
|:---|:---|:---|
| `a.LeMaxLeft(b)` | | `a <= a.Max(b)` |
| `a.LeMaxRight(b)` | | `b <= a.Max(b)` |
| `a.MaxLe(b, c, h1, h2)` | `a <= c`, `b <= c` | `a.Max(b) <= c` |
| `a.MinLeLeft(b)` | | `a.Min(b) <= a` |
| `a.MinLeRight(b)` | | `a.Min(b) <= b` |
| `a.LeMin(b, c, h1, h2)` | `c <= a`, `c <= b` | `c <= a.Min(b)` |

### 7.5 Division and remainder

| Law | Given | States |
|:---|:---|:---|
| `n.DivAddMod(d)` | | `d*(n/d) + n%d == n` |
| `n.ModLt(d, h)` | `0 < d` | `n % d < d` |
| `n.DivOne()` | | `n / 1 == n` |
| `n.ModOne()` | | `n % 1 == 0` |
| `n.ZeroDiv()` | | `0 / n == 0` |
| `n.ZeroMod()` | | `0 % n == 0` |

They are proved by facts about the loops `DivAux` and `ModAux`:

| Law | Given | States |
|:---|:---|:---|
| `f.DivModAux(m, n, h)` | `m < f` | `n*Nat.DivAux(f, m, n) + Nat.ModAux(f, m, n) == m` |
| `f.ModAuxBound(m, n, hn, h)` | `0 < n`, `m < f` | `Nat.ModAux(f, m, n) < n` |
| `k.DivAuxSucc(m, n, h1, h2)` | `1 <= n`, `n <= m` | `Nat.DivAux(k+1, m, n) == Nat.DivAux(k, m-n, n) + 1` |
| `k.ModAuxSucc(m, n, h1, h2)` | `1 <= n`, `n <= m` | `Nat.ModAux(k+1, m, n) == Nat.ModAux(k, m-n, n)` |
| `k.DivAuxLt(m, n, h)` | `m < n` | `Nat.DivAux(k+1, m, n) == 0` |
| `k.ModAuxLt(m, n, h)` | `m < n` | `Nat.ModAux(k+1, m, n) == m` |
| `f.DivAuxOne(m, h)` | `m <= f` | `Nat.DivAux(f+1, m, 1) == m` |
| `f.ModAuxOne(m, h)` | `m <= f` | `Nat.ModAux(f+1, m, 1) == 0` |

Divisibility, `Gcd`, and primes are in `std/nat`.

### 7.6 Boolean tests

| Law | Given | States |
|:---|:---|:---|
| `n.BeqRefl()` | | `Nat.Beq(n, n) == true` |
| `n.EqOfBeq(m, h)` | `Nat.Beq(n, m) == true` | `n == m` |
| `n.BeqOfEq(m, h)` | `n == m` | `Nat.Beq(n, m) == true` |
| `n.NeOfBeqFalse(m, h)` | `Nat.Beq(n, m) == false` | `n != m` |
| `m.BleFalse(n, h)` | `m < n` | `Nat.Ble(n, m) == false` |

## 8. Laws of Int

The proofs view an integer as a difference `a - b` of two naturals, `SubNatNat(a, b)`, and take each law from `Nat`. The helpers for this start with a lowercase letter (`rep`, `addSS`, …) and are not meant for use elsewhere.

### 8.1 Ring laws

| Law | States |
|:---|:---|
| `x.AddZero()` | `x + 0 == x` *simp* |
| `x.ZeroAdd()` | `0 + x == x` *simp* |
| `x.AddComm(y)` | `x + y == y + x` |
| `x.AddAssoc(y, z)` | `x + y + z == x + (y+z)` |
| `x.AddAddAdd(y, z, w)` | `x + y + (z+w) == x + z + (y+w)` |
| `x.AddRightCommI(y, z)` | `x + y + z == x + z + y` |
| `x.AddNeg()` | `x + -x == 0` *simp* |
| `x.NegNeg()` | `-(-x) == x` *simp* |
| `x.NegAdd(y)` | `-(x + y) == -x + -y` |
| `x.SubEq(y)` | `x - y == x + -y` |
| `x.MulZero()` | `x * 0 == 0` *simp* |
| `x.ZeroMul()` | `0 * x == 0` |
| `x.MulOne()` | `x * 1 == x` *simp* |
| `x.OneMul()` | `1 * x == x` *simp* |
| `x.NegOneMul()` | `(-1) * x == -x` |
| `x.MulComm(y)` | `x * y == y * x` |
| `x.MulAssoc(y, z)` | `x * y * z == x * (y*z)` |
| `x.LeftDistrib(y, z)` | `x*(y+z) == x*y + x*z` |
| `x.RightDistrib(y, z)` | `(x + y)*z == x*z + y*z` |

### 8.2 Subtraction

| Law | Given | States |
|:---|:---|:---|
| `x.AddSubCancelLeft(y)` | | `x + y - x == y` |
| `x.AddSubCancelRight(y)` | | `x + y - y == x` |
| `a.AddSubSelf(b)` | | `a + (b-a) == b` |
| `c.SubAddSub(b, a)` | | `c - b + (b-a) == c - a` |
| `b.AddSubAdd(a, k)` | | `b + k - (a+k) == b - a` |
| `a.EqOfSubZero(b, h)` | `b - a == 0` | `a == b` |

### 8.3 Order

| Law | Given | States |
|:---|:---|:---|
| `a.LeRefl()` | | `a <= a` |
| `a.LeTrans(b, c, h1, h2)` | `a <= b`, `b <= c` | `a <= c` |
| `a.LtTrans(b, c, h1, h2)` | `a < b`, `b < c` | `a < c` |
| `a.LtLeTrans(b, c, h1, h2)` | `a < b`, `b <= c` | `a < c` |
| `a.LeLtTrans(b, c, h1, h2)` | `a <= b`, `b < c` | `a < c` |
| `a.LtOfLtLe(b, c, d, h1, h2, h3)` | `a < b`, `b <= c`, `c == d` | `a < d` |
| `a.LeOfLt(b, h)` | `a < b` | `a <= b` |
| `a.AddLeAdd(b, k, h)` | `a <= b` | `a + k <= b + k` |
| `a.LeAddOne()` | | `a <= a + 1` |
| `a.LtAddOne()` | | `a < a + 1` |
| `a.LtAddOneOfLe(b, h)` | `a <= b` | `a < b + 1` |

In terms of `NonNeg`:

| Law | Given | States |
|:---|:---|:---|
| `z.ZeroLeOf(h)` | `NonNeg(z)` | `0 <= z` |
| `z.NonNegOr()` | | `NonNeg(z) \|\| NonNeg(-z-1)` |
| `z.NotNonNeg(h)` | `!NonNeg(z)` | `NonNeg(-z - 1)` |
| `c.NotNonNegNeg(h1, h2)` | `NonNeg(c)`, `c < 0` | `False` |
| `a.EqNonNeg(b, h)` | `a == b` | `NonNeg(b - a)` |
| `a.NeCases(b, h)` | `!(a == b)` | `NonNeg(b - a - 1) \|\| NonNeg(-(b - a)-1)` |
| `z.NeZeroCases(h)` | `!(z == 0)` | `NonNeg(z - 1) \|\| NonNeg(-z-1)` |
| `NonNegScale(a, x, h)` | `NonNeg(x)` | `NonNeg(Int.OfNat(a) * x)` |
| `PosOfMulPos(g, y, hg, h)` | `1 <= g`, `1 <= Int.OfNat(g) * y` | `1 <= y` |

### 8.4 From Nat to Int

These are methods of `Nat`:

| Law | Given | States |
|:---|:---|:---|
| `a.OfNatNonNeg()` | | `0 <= Int.OfNat(a)` |
| `a.OfNatLe(b, h)` | `a <= b` | `Int.OfNat(a) <= Int.OfNat(b)` |
| `a.OfNatLt(b, h)` | `a < b` | `Int.OfNat(a) < Int.OfNat(b)` |
| `m.OfNatSub(n, h)` | `n <= m` | `Int.OfNat(m - n) == Int.OfNat(m) - Int.OfNat(n)` |
| `m.NatSubCases(n)` | | `n <= m && Int.OfNat(m-n) == Int.OfNat(m) - Int.OfNat(n) \|\| m < n && Int.OfNat(m-n) == 0` |
| `x.NatDivMod(k, hk)` | `0 < k` | `Int.OfNat(x) == Int.OfNat(k)*Int.OfNat(x/k) + Int.OfNat(x%k) && Int.OfNat(x%k) < Int.OfNat(k)` |

## 9. Algebra

Four classes state the laws that `ring` and `linarith` need. Each embeds the one before.

![The ladder of algebraic classes.](figures/prelude_algebra.svg)

The laws are members, so they work in every instance: `AddComm(a, b)` proves `a + b == b + a` in any `CommSemiring`.

**`CommSemiring[R]`**, with `+`, `*`, `^`, and numerals:

| Law | States |
|:---|:---|
| `AddAssoc(a, b, c)` | `a + b + c == a + (b+c)` |
| `AddComm(a, b)` | `a + b == b + a` |
| `ZeroAdd(a)` | `0 + a == a` |
| `MulAssoc(a, b, c)` | `a * b * c == a * (b*c)` |
| `MulComm(a, b)` | `a * b == b * a` |
| `OneMul(a)` | `1 * a == a` |
| `LeftDistrib(a, b, c)` | `a*(b+c) == a*b + a*c` |
| `ZeroMul(a)` | `0 * a == 0` |
| `OfNatSucc(n)` | the numeral `n + 1` is the numeral `n` plus `1` |
| `PowZero(a)`, `PowSucc(a, n)` | `a^0 == 1`, `a^(n+1) == a^n * a` |

**`CommRing[R]`** adds negation and subtraction:

| Law | States |
|:---|:---|
| `AddNeg(a)` | `a + -a == 0` |
| `SubEq(a, b)` | `a - b == a + -b` |

**`Field[K]`** adds division. Division is total: `a / 0` is `0`.

| Member | States |
|:---|:---|
| `Inv(a)` | the inverse of `a`, a value |
| `MulInv(a, h)` | `a * Inv(a) == 1`, given `a != 0` |
| `InvZero` | `Inv(0) == 0` |
| `DivEq(a, b)` | `a / b == a * Inv(b)` |
| `ZeroNeOne` | `0 != 1` |

**`LinearOrderedField[K]`** adds the order:

| Law | States |
|:---|:---|
| `LeRefl(a)`, `LeTrans(a, b, c, h1, h2)`, `LeAntisymm(a, b, h1, h2)` | `<=` is a partial order |
| `LeTotal(a, b)` | `a <= b \|\| b <= a` |
| `LeOrLt(a, b)` | `a <= b \|\| b < a` |
| `LtIffLe(a, b)` | `a < b <-> a <= b && a != b` |
| `AddLeAdd(a, b, c, h)` | `a + c <= b + c`, given `a <= b` |
| `MulPos(a, b, ha, hb)` | `0 < a * b`, given `0 < a` and `0 < b` |
| `ZeroLtOne` | `0 < 1` |

An instance for your type gives it the tactics as well. This theorem holds in every commutative ring:

```go
theorem SquareDiff[R CommRing](a, b R) (a - b)*(a+b) == a^2 - b^2 { ring }

theorem Middle[K LinearOrderedField](a, b K, h a < b) a < (a+b) / 2 { linarith }
```

**Laws that follow.** In every `CommSemiring`:

| Law | States |
|:---|:---|
| `AddZero(a)` | `a + 0 == a` |
| `MulOne(a)` | `a * 1 == a` |
| `MulZero(a)` | `a * 0 == 0` |
| `AddMul(a, b, c)` | `(a + b)*c == a*c + b*c` |
| `AddLeftComm(a, b, c)` | `a + (b+c) == b + (a+c)` |
| `MulLeftComm(a, b, c)` | `a * (b*c) == b * (a*c)` |
| `AddAddAddComm(a, b, c, d)` | `a + b + (c+d) == a + c + (b+d)` |
| `MulMulComm(a, b, c, d)` | `a * b * (c*d) == a * c * (b*d)` |
| `OfNatAdd(m, n)` | `R(OfNat.ofNat(m + n)) == R(OfNat.ofNat(m)) + R(OfNat.ofNat(n))` |
| `OfNatMul(m, n)` | `R(OfNat.ofNat(m * n)) == R(OfNat.ofNat(m)) * R(OfNat.ofNat(n))` |

In every `CommRing`:

| Law | Given | States |
|:---|:---|:---|
| `NegAdd(a)` | | `-a + a == 0` |
| `NegUnique(a, b, h)` | `a + b == 0` | `b == -a` |
| `NegNeg(a)` | | `-(-a) == a` |
| `NegAddDist(a, b)` | | `-(a + b) == -a + -b` |
| `MulNeg(a, b)` | | `a * -b == -(a * b)` |
| `NegMul(a, b)` | | `-a * b == -(a * b)` |
| `SubZero(a)` | | `a - 0 == a` |
| `MulSubSub(a, b, c, d)` | | `(a + -b) * (c + -d) == a * c + b * d + -(a*d+b*c)` |
| `SubOfAddEq(p1, n1, p2, n2, h)` | `p1 + n2 == p2 + n1` | `p1 - n1 == p2 - n2` |

In every `LinearOrderedField`:

| Law | Given | States |
|:---|:---|:---|
| `LeOfLt(a, b, h)` | `a < b` | `a <= b` |
| `NeOfLt(a, b, h)` | `a < b` | `a != b` |
| `LtOfLeNe(a, b, h1, h2)` | `a <= b`, `a != b` | `a < b` |
| `LtIrrefl(a, h)` | `a < a` | `False` |
| `LtLeTrans(a, b, c, h1, h2)` | `a < b`, `b <= c` | `a < c` |
| `LeOfNotLt(a, b, h)` | `!(a < b)` | `b <= a` |
| `LtOfNotLe(a, b, h)` | `!(a <= b)` | `b < a` |
| `AddNonneg(a, b, ha, hb)` | `0 <= a`, `0 <= b` | `0 <= a + b` |
| `AddPosNonneg(a, b, ha, hb)` | `0 < a`, `0 <= b` | `0 < a + b` |
| `AddNonnegPos(a, b, ha, hb)` | `0 <= a`, `0 < b` | `0 < a + b` |
| `MulNonneg(a, b, ha, hb)` | `0 <= a`, `0 <= b` | `0 <= a * b` |

Groups, monoids, and rings that need not be commutative are in `std/algebra`, and the rational numbers, `Rat`, in `std/rat`.

## 10. Well-founded recursion

A function with a `decreasing` clause must get smaller at each call, in an order that has no endless descent. Such an order is *well-founded*.

![Well-founded recursion: the measure decreases at every call.](figures/term_wf.svg)

```go
func log2(n Nat) Nat decreasing n {
    if h := n < 2 { 0 } else { log2(n / 2) + 1 }
}

#eval log2(1000) // 9
```

The elaborator turns such a function into `WellFounded.Fix`. You need the names below only to define a measure of your own.

| Name | Meaning |
|:---|:---|
| `Acc[A, r](x)` | `x` is *accessible*: every `y` with `r(y, x)` is. Made with `Acc.Intro(h)` |
| `WellFounded[A, r]` | every value is accessible: `h.apply(a)` |
| `WellFounded.Fix(h, F, x)` | recursion: `F` computes the result for `x` from the results for smaller values |
| `WellFoundedRelation[A]` | the class that `decreasing` looks up: `rel`, with a proof `wf` |
| `InvImage(rb, f)` | compares `a` and `b` by `f(a)` and `f(b)` |
| `Lex[X, Y, rx, ry]` | the order of pairs: first components first (`Left`), then second (`Right`) |

`WellFoundedRelation` has instances for `Nat`, by `<`, and for `Prod[A, B]`, by `Lex`.

| Theorem | States |
|:---|:---|
| `NatLtWf` | `<` on `Nat` is well-founded |
| `InvImageWf(rb, f, h)` | `InvImage(rb, f)` is, if `rb` is |
| `LexWf(hx, hy)` | `Lex` is, if both orders are |
| `WellFounded.FixEq` | `Fix(h, F, x)` unfolds to `F` applied to `x` |
| `WfGen(k, h)` | the same fact as `h`, in a form that makes evaluation fast |

The rest are steps of these proofs: `Acc.Inv`, `Acc.Fix`, `Acc.FixEq`, `InvImageAcc`, `LexAcc`, and `Nat.AccLt`.

## 11. Behind the tactics

A tactic builds a proof, and the kernel checks it in the user's package. So the lemmas in these proofs must be visible everywhere, which is why they are here. You can use the laws of §11.1 and §11.4 directly. The rest you will meet only in printed proof terms. How the tactics work is described in [Tactics.md](Tactics.md).

### 11.1 simp

`simp` rewrites with these rules, besides those marked *simp* in the other sections:

| Law | States |
|:---|:---|
| `AndTrue()` | `a && True <-> a` *simp* |
| `TrueAnd()` | `True && a <-> a` *simp* |
| `AndFalse()` | `a && False <-> False` *simp* |
| `FalseAnd()` | `False && a <-> False` *simp* |
| `OrTrue()` | `a \|\| True <-> True` *simp* |
| `TrueOr()` | `True \|\| a <-> True` *simp* |
| `OrFalse()` | `a \|\| False <-> a` *simp* |
| `FalseOr()` | `False \|\| a <-> a` *simp* |
| `NotTrue()` | `!True <-> False` *simp* |
| `NotFalseIff()` | `!False <-> True` *simp* |
| `TrueImp()` | `(True -> a) <-> a` *simp* |
| `FalseImp()` | `(False -> a) <-> True` *simp* |
| `ImpTrue()` | `(a -> True) <-> True` *simp* |
| `EqSelf(x)` | `(x == x) <-> True` *simp* |
| `IffSelf()` | `(a <-> a) <-> True` *simp* |
| `IffTrue()` | `(a <-> True) <-> a` *simp* |
| `TrueIff()` | `(True <-> a) <-> a` *simp* |
| `IffFalse()` | `(a <-> False) <-> !a` *simp* |
| `FalseIff()` | `(False <-> a) <-> !a` *simp* |
| `ExistsFalse()` | `(exists(x A) False) <-> False` *simp* |
| `ForallTrue()` | `(forall(x A) True) <-> True` *simp* |

It rewrites inside a proposition with *congruences*, one for each connective:

| Law | Given | States |
|:---|:---|:---|
| `AndCongr(ha, hb)` | `a <-> a2`, `b <-> b2` | `a && b <-> a2 && b2` |
| `OrCongr(ha, hb)` | `a <-> a2`, `b <-> b2` | `a \|\| b <-> a2 \|\| b2` |
| `NotCongr(ha)` | `a <-> a2` | `!a <-> !a2` |
| `ImpCongr(ha, hb)` | `a <-> a2`, `b <-> b2` | `(a -> b) <-> (a2 -> b2)` |
| `ImpCongrCtx(ha, hb)` | `a <-> a2`, `a2 -> (b <-> b2)` | `(a -> b) <-> (a2 -> b2)` |
| `IffCongr(ha, hb)` | `a <-> a2`, `b <-> b2` | `(a <-> b) <-> (a2 <-> b2)` |
| `ForallCongr(h)` | `forall(x A) p(x) <-> q(x)` | `(forall(x A) p(x)) <-> (forall(x A) q(x))` |
| `ExistsCongr(h)` | `forall(x A) p(x) <-> q(x)` | `(exists(x A) p(x)) <-> (exists(x A) q(x))` |
| `IffTrueIntro(h)` | `a` | `a <-> True` |
| `IffFalseIntro(h)` | `!a` | `a <-> False` |

### 11.2 Proof by reflection

`omega` and `ring` do not write out each step. They turn the goal into data, let the kernel run a checking function on it, and apply one theorem: if the check says `true`, the goal holds.

![Proof by reflection, as ring does it; omega is alike.](figures/prelude_reflect.svg)

### 11.3 omega

`omega` proves linear facts about `Nat` and `Int`. It refutes a list of facts, each of the form "this sum is not negative".

| Step | Names |
|:---|:---|
| **Terms** | `Term`: `Atom`, `Lit`, `Plus`, `Minus`, `Opp`, `Times`, `TimesR`. `t.Denote(xs)` is the user's expression, with the atoms `xs`; `GetInt` finds an atom |
| **Sums** | `Lin`: a constant `c` and coefficients `cs`. `t.Linear()` makes one, and `p.Eval(xs)` is its value |
| **Operations on sums** | `Lin.Add`, `Lin.Scale`, `Lin.Not`; on coefficients, `Dot`, `AddCs`, `ScaleCs`, `UnitCs` |
| **Facts** | `Holds(fs, xs)`: every sum in `fs` is non-negative; `GetLin` picks one |
| **Certificate** | a list of `Step`s: `Comb` adds multiples of two facts, `Tight` rounds, `Split` makes two cases |
| **Check** | `Check(fuel, fs, steps)` replays the steps, with `Step.Ok`, `Step.Fact`, `Refutes`, `IntsEq`, `AllZero`, `TakeSteps`, `DropSteps` |
| **Soundness** | `CheckSound`: if `Check` is `true`, the facts cannot all hold |

`simp` uses the same terms to sort sums: `Term.NormEq` proves two terms equal if `Lin.Same`, by `CsEq`, finds their sums equal.

Lemmas that proofs of soundness go through:

- on sums: `DotAdd`, `DotScale`, `DotUnit`, `DotZero`, `Lin.EvalAdd`, `Lin.EvalScale`, `Term.DenoteLinear`, `Term.LinearFact`;
- on steps: `GetHolds`, `TightSound`, `Step.StepSound`, `Lin.SplitSound`;
- on tests: `IntsEqSound`, `CsEqSound`.

To read the goal and the hypotheses, `omega` uses laws of §6, §7, and §8, and these, which need `p` to be decidable, except `OrElim` and `NotOrAnd`:

| Law | Given | States |
|:---|:---|:---|
| `OrElim(h, f, g)` | `p \|\| q`, `p -> False`, `q -> False` | `False` |
| `NotAndOr(h)` | `!(p && q)` | `!p \|\| !q` |
| `NotOrAnd(h)` | `!(p \|\| q)` | `!p && !q` |
| `ImpCases(h)` | `p -> q` | `!p \|\| q` |
| `NotNotElim(h)` | `!!p` | `p` |

### 11.4 linarith

`linarith` adds up multiples of the facts until they contradict each other. It works in a `LinearOrderedField`, with the laws of §9 and these:

| Law | Given | States |
|:---|:---|:---|
| `SubNonneg(a, b, h)` | `a <= b` | `0 <= b - a` |
| `SubPos(a, b, h)` | `a < b` | `0 < b - a` |
| `EqSubNonneg(a, b, h)` | `a == b` | `0 <= b - a` |
| `LtByContra(a, b, h)` | `b <= a -> False` | `a < b` |
| `LeByContra(a, b, h)` | `b < a -> False` | `a <= b` |
| `EqByContra(a, b, h1, h2)` | `b < a -> False`, `a < b -> False` | `a == b` |
| `NonnegOfEq(s, c, h, e)` | `0 <= s`, `s == c` | `0 <= c` |
| `PosOfEq(s, c, h, e)` | `0 < s`, `s == c` | `0 < c` |

With numerals, where `OfNat.ofNat(n)` is the numeral `n`:

| Law | Given | States |
|:---|:---|:---|
| `NumNonneg(n)` | | `K(0) <= OfNat.ofNat(n)` |
| `NumPos(n)` | | `K(0) < OfNat.ofNat(n+1)` |
| `NumMulNonneg(n, e, h)` | `0 <= e` | `0 <= K(OfNat.ofNat(n)) * e` |
| `NumMulPos(n, e, h)` | `0 < e` | `0 < K(OfNat.ofNat(n+1)) * e` |
| `NumMulDiv(n, e)` | | `K(OfNat.ofNat(n+1)) * (e/OfNat.ofNat(n+1)) == e` |
| `NotNonnegNeg(n, h)` | `K(0) <= -OfNat.ofNat(n+1)` | `False` |
| `NotPosNeg(n, h)` | `K(0) < -OfNat.ofNat(n+1)` | `False` |

### 11.5 ring

`ring` brings both sides to a normal form: a sorted sum of products. It compares the two forms.

| Step | Names |
|:---|:---|
| **Expressions** | `RingExpr`: `Atom`, `Num`, `Add`, `Mul`, `Pow`, `Neg`, `Sub`. Its value is `DenoteS` in a semiring and `DenoteR` in a ring; `RingAtom` finds an atom |
| **Monomials** | `Mono`: a coefficient `c` and variables `vs`; its value is `MonoD`, with `VarsProd` for the variables |
| **Polynomials** | a sorted `List[Mono]`; its value is `PolyD` |
| **Operations** | `AddPoly`, `MulPoly`, `PowPoly`, `OnePoly`, by `AddMono`, `MulMono`, `Merge`, `MergeAux`, `InsertVar`, `MulVars`; the order is `VarsLt` |
| **Check in a semiring** | `Norm` gives the normal form, and `RingCheck` compares, with `PolyBeq` and `VarsEq` |
| **Check in a ring** | `NormPair` gives a `PolyPair`, a difference `p - n` of two polynomials with value `PairD`, by `AddPair`, `MulPair`, `NegPair`, `PowPair`; `RingCheckR` compares |
| **Soundness** | `RingCheckSound` and `RingCheckRSound`: if the check is `true`, the sides are equal |

Each operation has a lemma that says what it does to the value:

- on polynomials: `InsertVarProd`, `MulVarsProd`, `MonoZero`, `AddMonoD`, `MergeAuxD`, `AddPolyD`, `MonoMulD`, `MulMonoD`, `MulPolyD`, `OnePolyD`, `PowPolyD`, `NormD`;
- on pairs: `AddPairD`, `NegPairD`, `MulPairD`, `PowPairD`, `NormPairD`;
- on tests: `VarsEqSound`, `PolyBeqSound`.

## 12. Finding things

**Try a tactic first:**

| Goal | Tactic |
|:---|:---|
| linear, on `Nat` or `Int` | `omega` |
| an equation with products | `ring` |
| linear, in an ordered field | `linarith` |
| closed, as `3 < 5` | `decide` |
| simplification | `simp`; `simp?` names the rules it used |

**Guess the name.** A law is named after what it states, from left to right:

| Word | Means | Example |
|:---|:---|:---|
| `Comm`, `Assoc` | swap, regroup | `AddComm`, `MulAssoc` |
| `Zero`, `One`, `Succ` | that operand | `AddZero`: `n + 0`; `ZeroAdd`: `0 + n` |
| `Refl`, `Symm`, `Trans`, `Antisymm` | properties of a relation | `LeTrans` |
| `XOfY` | `X`, given `Y` | `LeOfLt`: `<=` from `<` |
| `Left`, `Right` | the side | `LeAddRight` |
| `Self` | an operand twice | `SubSelf` |

**Ask the checker.** `#check` prints the type of a name, and `#axioms` the axioms it uses:

```go
#check Nat.LeAddRight  // Nat.LeAddRight(n, m Nat) n <= n + m
#axioms Nat.LeAddRight // Nat.LeAddRight depends on no axioms
```

**Instances by name:**

| Class | Instances |
|:---|:---|
| `Add` | `NatAdd`, `IntAdd` |
| `Sub` | `NatSub`, `IntSub` |
| `Mul` | `NatMul`, `IntMul` |
| `Div` | `NatDiv` |
| `Mod` | `NatMod` |
| `Pow` | `IntPow`, `NatPow` |
| `Neg` | `IntNeg` |
| `LT` | `NatLT`, `IntLT` |
| `LE` | `NatLE`, `IntLE` |
| `OfNat` | `NatOfNat`, `IntOfNat` |
| `BitAnd` | `BoolBitAnd` |
| `BitOr` | `BoolBitOr` |
| `BitXor` | `BoolBitXor` |
| `Complement` | `BoolComplement` |
| `Coe` | `NatToInt` |
| `Trans` | `EqTrans`, `TransEq`, `NatLeLe`, `NatLtLe`, `NatLeLt`, `NatLtLt`, `IntLeLe`, `IntLtLe`, `IntLeLt`, `IntLtLt` |
| `Inhabited` | `NatInhabited`, `IntInhabited`, `BoolInhabited`, `CharInhabited`, `StringInhabited`, `PropInhabited`, `TrueInhabited`, `ListInhabited`, `ProdInhabited`, `FuncInhabited` |
| `Decidable` | `BoolDec`, `NatDecEq`, `IntDecLe`, `IntDecLt`, `IntDecEq`, `TrueDec`, `FalseDec`, `NotDec`, `AndDec`, `OrDec`, `IffDec`, `DecEqDec` |
| `DecidableEq` | `NatDecidableEq`, `IntDecidableEq`, `BoolDecidableEq`, `CharDecidableEq`, `ListDecidableEq`, `StringDecidableEq`, `ProdDecidableEq` |
| `WellFoundedRelation` | `NatWfRel`, `ProdWfRel` |
| `CommSemiring` | `NatCommSemiring` |
| `CommRing` | `IntCommRing` |

To add something to the prelude, read [std/README.md](../std/README.md) first: most things belong in a package.
