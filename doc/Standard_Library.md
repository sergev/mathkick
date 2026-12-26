# The Mathkick Standard Library

The standard library is a set of packages that come with Mathkick, under `std/`. This document says what each package is for and lists everything in it. The prelude, which every package sees without an import, has a guide of its own: [Prelude.md](Prelude.md). To learn the language, start with the [Tutorial](Tutorial.md).

## 1. Overview

![The packages of the standard library, by topic, and their imports.](figures/std_map.svg)

| I need… | Package | Section |
|:---|:---|:---|
| to substitute or cast along an equation | `eq` | §2.1 |
| laws of `&&`, `\|\|`, `!`, `exists` | `logic` | §2.2 |
| excluded middle, or a choice | `classical` | §2.3 |
| laws of `Bool` | `bool` | §3.1 |
| a value that may be missing | `option` | §3.2 |
| a value of one of two types | `sum` | §3.3 |
| laws of pairs | `prod` | §3.4 |
| values that satisfy a condition | `subtype` | §3.5 |
| numbers below a bound, or indices | `fin` | §3.6 |
| functions on lists, membership, sorting | `list` | §4.1 |
| functions on strings | `strings` | §4.2 |
| orders, `Min`, `Max` | `order` | §5 |
| divisibility, `Gcd`, primes, powers | `nat` | §6.1 |
| rational numbers | `rat` | §6.2 |
| sets | `set` | §7 |
| groups, monoids, rings | `algebra` | §8 |

**Importing.** Import a package by its path, and use its names with the package's name in front. Methods need no prefix: once `std/list` is imported, every list has `Length`.

```go
import (
    "std/list"
    "std/nat"
)

#eval List.Length({7, 8, 9})         // 3
#eval nat.Gcd(12, 18)                // 6
#eval decide(list.Mem(8, {7, 8, 9})) // true
```

As in Go, an unused import is an error. To import a package only for its instances or `simp` rules, write `import _ "std/list"`.

**Axioms.** Most packages use none. Three do:

| Package | Axioms |
|:---|:---|
| `logic` | `Propext`, which it declares, and `Quot.Sound` |
| `classical` | `Choice`, which it declares, `Propext`, and `Quot.Sound` |
| `set` | `Propext` and `Quot.Sound` |

An import adds no axiom by itself: only the theorems that use one depend on it, and `#axioms` shows which. Take care with `classical`: once it is imported, an `if` on an undecidable condition uses its axioms without a word.

**Reading the tables.** A law is shown as a call from your code, with what it needs ("Given") and what it proves ("States"). *simp* marks the rules that `simp` uses once the package is imported. Implicit arguments are left out. The statements are copied from the source, where the package's own names have no prefix: in the tables of `nat`, `Gcd` means `nat.Gcd`.

## 2. Logic and equality

### 2.1 eq

More tools for `==` than the prelude has. Most proofs need only `rewrite`.

```go
import "std/eq"

theorem Even(p func(n Nat) Prop, a, b Nat, h a == b, ha p(a)) p(b) { exact eq.Subst(h, ha) }
```

| Law | Given | States |
|:---|:---|:---|
| `eq.Subst(h, ha)` | `a == b` | `p(b)` |
| `eq.CongrFun(h, x)` | `f == g` | `f(x) == g(x)` |
| `eq.Congr(hf, h)` | `f == g`, `a == b` | `f(a) == g(b)` |
| `eq.CongrArg2(f, ha, hb)` | `a1 == a2`, `b1 == b2` | `f(a1, b1) == f(a2, b2)` |
| `eq.NeOfNe(h)` | `f(a) != f(b)` | `a != b` |

**Casts** move a value along an equation of types, `h : X == Y`:

| Function | Result |
|:---|:---|
| `h.Mp(x)` | `x : X` as a value of `Y` |
| `h.Mpr(y)` | `y : Y` as a value of `X` |

| Law | Given | States |
|:---|:---|:---|
| `eq.CastRefl(x)` | | `Cast(Eq.Refl, x) == x` |
| `eq.CastCast(h1, h2, x)` | `X == Y`, `Y == Z` | `Cast(h2, Cast(h1, x)) == Cast(h1.Trans(h2), x)` |
| `eq.MpMpr(h, y)` | `X == Y` | `h.Mp(h.Mpr(y)) == y` |

**Heterogeneous equality**, `HEq`, compares values whose types may differ:

| Law | Given | States |
|:---|:---|:---|
| `h.ToHEq()` | `a == b` | `HEq[A, a](A, b)` |
| `h.Symm()` | `HEq[A, a](X, y)` | `HEq[X, y](A, a)` |
| `h1.Trans(h2)` | `HEq[A, a](X, y)`, `HEq[X, y](C, z)` | `HEq[A, a](C, z)` |
| `eq.CastHEq(h, x)` | `X == Y` | `HEq[Y, Cast(h, x)](X, x)` |

### 2.2 logic

The laws of the connectives, and the axiom `Propext`: equivalent propositions are equal. With it, `rewrite` can use a `<->` as an equation.

```go
import "std/logic"

theorem Neither(p, q Prop, h !(p || q)) !q { exact logic.NotOr().mp(h).right }

theorem Swapped(p, q, r Prop, h p && q -> r) q && p -> r {
    rewrite logic.AndComm()
    exact h
}
```

| Law | Given | States |
|:---|:---|:---|
| `logic.AndComm()` | | `a && b <-> b && a` |
| `logic.AndAssoc()` | | `(a && b) && c <-> a && (b && c)` |
| `logic.OrComm()` | | `a \|\| b <-> b \|\| a` |
| `logic.OrAssoc()` | | `(a \|\| b) \|\| c <-> a \|\| (b \|\| c)` |
| `logic.AndOrDistrib()` | | `a && (b \|\| c) <-> a && b \|\| a && c` |
| `logic.OrAndDistrib()` | | `a \|\| b && c <-> (a \|\| b) && (a \|\| c)` |
| `logic.NotOr()` | | `!(a \|\| b) <-> !a && !b` |
| `logic.NotAndOfNotOr(h)` | `!a \|\| !b` | `!(a && b)` |
| `logic.NotIffNot(h)` | `a <-> b` | `!a <-> !b` |
| `logic.NotNotIntro(x)` | `a` | `!!a` |
| `logic.Mt(h, hnb)` | `a -> b`, `!b` | `!a` |
| `logic.NotFalse()` | | `!False` |
| `logic.FalseElim(h)` | `False` | `a` |

With `exists`:

| Law | Given | States |
|:---|:---|:---|
| `h.Elim(f)` | `exists(x A) p(x)`, `forall(x A) p(x) -> b` | `b` |
| `logic.NotExists()` | | `!(exists(x A) p(x)) <-> forall(x A) !p(x)` |
| `logic.ExistsImp(f, h)` | `forall(x A) p(x) -> q(x)`, `exists(x A) p(x)` | `exists(x A) q(x)` |

With the axiom:

| Law | Given | States |
|:---|:---|:---|
| `logic.Propext(h)` | `a <-> b` | `a == b` |
| `logic.EqTrue(x)` | `a` | `a == True` |
| `logic.EqFalse(n)` | `!a` | `a == False` |
| `logic.AndTrueEq()` | | `(a && True) == a` |
| `logic.AndCommEq()` | | `(a && b) == (b && a)` |

The rules for `True` and `False` that `simp` uses are in the prelude.

### 2.3 classical

Classical logic: every proposition is true or false, even if no one can decide which. It rests on the axiom `Choice`: a nonempty type has an element.

```go
import "std/classical"

theorem Premise(p, q Prop, h !(p -> q)) p {
    cases classical.Em(p) {
    case Inl(hp): exact hp
    case Inr(hn):
        exfalso
        apply h
        intro hp
        contradiction
    }
}
```

| Law | Given | States |
|:---|:---|:---|
| `classical.Choice(h)` | `Nonempty[A]` | `A` |
| `classical.Em(q)` | | `q \|\| !q` |
| `classical.ByContradiction(h)` | `!q -> False` | `q` |
| `classical.NotNot(h)` | `!!q` | `q` |
| `classical.ChooseSpec(h)` | `exists(x A) p(x)` | `p(Choose(h))` |
| `classical.Skolem(h)` | `forall(x A) exists(y B) r(x, y)` | `exists(f func(x A) B) forall(x A) r(x, f(x))` |

| Name | Meaning |
|:---|:---|
| `classical.Choose(h)` | some element with the property, given `h : exists(x A) p(x)`; `ChooseSpec` proves that it has it |
| `classical.IndefiniteDescription(h)` | the element and the proof, as a pair |
| `classical.PropDecidable` | an instance: every proposition is `Decidable`, so `if` takes any condition |

Values made by `Choice` do not compute, so `#eval` and `decide` stop at them. `PropDecidable` has the lowest priority, so conditions that can be computed still are.

## 3. Small types

![What a value of each small type holds.](figures/std_types.svg)

### 3.1 bool

The laws of `not`, `and`, `or`, and `decide`. Import it for `simp`, which then turns Boolean equations into propositions.

```go
import _ "std/bool"

theorem Both(x, y Bool, h and(x, y) == true) y == true {
    simp at h
    exact h.right
}
```

| Law | States |
|:---|:---|
| `x.AndComm(y)` | `and(x, y) == and(y, x)` |
| `x.AndAssoc(y, z)` | `and(and(x, y), z) == and(x, and(y, z))` |
| `x.OrComm(y)` | `or(x, y) == or(y, x)` |
| `x.OrAssoc(y, z)` | `or(or(x, y), z) == or(x, or(y, z))` |
| `x.AndSelf()` | `and(x, x) == x` *simp* |
| `x.OrSelf()` | `or(x, x) == x` *simp* |
| `x.AndNotSelf()` | `and(x, not(x)) == false` *simp* |
| `x.OrNotSelf()` | `or(x, not(x)) == true` *simp* |
| `x.AndOrDistrib(y, z)` | `and(x, or(y, z)) == or(and(x, y), and(x, z))` |
| `x.OrAndDistrib(y, z)` | `or(x, and(y, z)) == and(or(x, y), or(x, z))` |
| `x.NotAnd(y)` | `not(and(x, y)) == or(not(x), not(y))` *simp* |
| `x.NotOr(y)` | `not(or(x, y)) == and(not(x), not(y))` *simp* |
| `bool.NotTrue()` | `not(true) == false` *simp* |
| `bool.NotFalse()` | `not(false) == true` *simp* |

From Booleans to propositions:

| Law | States |
|:---|:---|
| `x.AndEqTrueIff(y)` | `and(x, y) == true <-> x == true && y == true` *simp* |
| `x.OrEqTrueIff(y)` | `or(x, y) == true <-> x == true \|\| y == true` *simp* |
| `x.AndEqFalseIff(y)` | `and(x, y) == false <-> x == false \|\| y == false` *simp* |
| `x.OrEqFalseIff(y)` | `or(x, y) == false <-> x == false && y == false` *simp* |
| `x.NotEqTrue()` | `not(x) == true <-> x == false` *simp* |
| `x.NotEqFalse()` | `not(x) == false <-> x == true` *simp* |
| `x.NeTrue()` | `x != true <-> x == false` *simp* |
| `x.NeFalse()` | `x != false <-> x == true` *simp* |
| `x.EqFalseOrEqTrue()` | `x == false \|\| x == true` |

With `decide`:

| Law | States |
|:---|:---|
| `bool.DecideEqTrueIff()` | `decide(p) == true <-> p` *simp* |
| `bool.DecideEqFalseIff()` | `decide(p) == false <-> !p` *simp* |
| `bool.DecideTrue()` | `decide(True) == true` *simp* |
| `bool.DecideFalse()` | `decide(False) == false` *simp* |
| `x.DecideEq()` | `decide(x == true) == x` *simp* |

### 3.2 option

`Option[A]` is a value that may be missing: `None`, or `Some(a)`. It does the work of a nil pointer or a second result `ok` in Go. It has decidable equality and a default value, `None`.

| Function | Result |
|:---|:---|
| `o.Map(f)` | `f` applied to the value, if there is one |
| `o.Bind(f)` | the same, for an `f` that returns an `Option` itself |
| `o.GetD(d)` | the value, or `d` if there is none |
| `o.Get(h)` | the value, given a proof `h` that there is one |
| `o.IsSome()`, `o.IsNone()` | whether there is a value, as a `Bool` |

```go
import "std/option"

func safeDiv(a, b Nat) option.Option[Nat] { if b == 0 { option.Option.None } else { option.Option.Some(a / b) } }

#eval safeDiv(17, 5).GetD(0)  // 3
#eval safeDiv(17, 0).IsSome() // false
```

| Law | Given | States |
|:---|:---|:---|
| `option.SomeInj(h)` | `Option.Some(a) == Option.Some(b)` | `a == b` |
| `option.SomeIff(a, b)` | | `Option.Some(a) == Option.Some(b) <-> a == b` *simp* |
| `option.SomeNeNone(a)` | | `Option.Some(a) != Option.None` *simp* |
| `option.NoneNeSome(a)` | | `Option.None != Option.Some(a)` *simp* |
| `o.Ext(p, h)` | `forall(a A) o == Option.Some(a) <-> p == Option.Some(a)` | `o == p` |

`Map` and `Bind`:

| Law | States |
|:---|:---|
| `option.MapNone(f)` | `Option.None.Map(f) == Option.None` *simp* |
| `option.MapSome(a, f)` | `Option.Some(a).Map(f) == Option.Some(f(a))` *simp* |
| `o.MapId()` | `o.Map(func(a A) { a }) == o` *simp* |
| `o.MapMap(f, g)` | `o.Map(f).Map(g) == o.Map(func(a A) { g(f(a)) })` *simp* |
| `o.MapEqNone(f)` | `o.Map(f) == Option.None <-> o == Option.None` |
| `option.BindNone(f)` | `Option.None.Bind(f) == Option.None` *simp* |
| `option.BindSome(a, f)` | `Option.Some(a).Bind(f) == f(a)` *simp* |
| `o.BindSomeRight()` | `o.Bind(Option.Some) == o` *simp* |
| `o.BindAssoc(f, g)` | `o.Bind(f).Bind(g) == o.Bind(func(a A) { f(a).Bind(g) })` |
| `o.MapEqBind(f)` | `o.Map(f) == o.Bind(func(a A) { Option.Some(f(a)) })` |

`GetD`, `Get`, and `IsSome`:

| Law | Given | States |
|:---|:---|:---|
| `option.GetDNone(d)` | | `Option.None.GetD(d) == d` *simp* |
| `option.GetDSome(a, d)` | | `Option.Some(a).GetD(d) == a` *simp* |
| `o.GetDMap(f, d)` | | `o.Map(f).GetD(f(d)) == f(o.GetD(d))` *simp* |
| `option.GetSome(a, h)` | `Option.Some(a).IsSome() == true` | `Option.Some(a).Get(h) == a` *simp* |
| `o.SomeGet(h)` | `o.IsSome() == true` | `Option.Some(o.Get(h)) == o` |
| `option.IsSomeNone()` | | `Option.None[A: A].IsSome() == false` *simp* |
| `option.IsSomeSome(a)` | | `Option.Some(a).IsSome() == true` *simp* |
| `o.IsSomeMap(f)` | | `o.Map(f).IsSome() == o.IsSome()` *simp* |
| `o.IsSomeIff()` | | `o.IsSome() == true <-> exists(a A) o == Option.Some(a)` |

### 3.3 sum

`Sum[A, B]` is a value of `A` or of `B`, tagged with its side: `Inl(a)` or `Inr(b)`. It has decidable equality.

| Function | Result |
|:---|:---|
| `s.Elim(f, g)` | `f(a)` on the left, `g(b)` on the right |
| `s.Map(f, g)` | the same, but keeps the side |
| `s.Swap()` | the value on the other side |
| `s.IsLeft()` | whether it is on the left, as a `Bool` |

| Law | Given | States |
|:---|:---|:---|
| `s.Cases()` | | `(exists(a A) s == Sum.Inl(a)) \|\| (exists(b B) s == Sum.Inr(b))` |
| `sum.InlInj(h)` | `Sum.Inl[B: B](a1) == Sum.Inl(a2)` | `a1 == a2` |
| `sum.InrInj(h)` | `Sum.Inr[A: A](b1) == Sum.Inr(b2)` | `b1 == b2` |
| `sum.InlIff(a1, a2)` | | `Sum.Inl[B: B](a1) == Sum.Inl(a2) <-> a1 == a2` *simp* |
| `sum.InrIff(b1, b2)` | | `Sum.Inr[A: A](b1) == Sum.Inr(b2) <-> b1 == b2` *simp* |
| `sum.InlNeInr(a, b)` | | `Sum.Inl(a) != Sum.Inr(b)` *simp* |
| `sum.InrNeInl(a, b)` | | `Sum.Inr(b) != Sum.Inl(a)` *simp* |
| `sum.ElimInl(a, f, g)` | | `Sum.Inl(a).Elim(f, g) == f(a)` *simp* |
| `sum.ElimInr(b, f, g)` | | `Sum.Inr(b).Elim(f, g) == g(b)` *simp* |
| `s.ElimSelf()` | | `s.Elim(Sum.Inl, Sum.Inr) == s` |
| `sum.SwapInl(a)` | | `Sum.Inl[B: B](a).Swap() == Sum.Inr(a)` *simp* |
| `sum.SwapInr(b)` | | `Sum.Inr[A: A](b).Swap() == Sum.Inl(b)` *simp* |
| `s.SwapSwap()` | | `s.Swap().Swap() == s` *simp* |
| `s.IsLeftSwap()` | | `s.Swap().IsLeft() == not(s.IsLeft())` |

### 3.4 prod

`Prod[A, B]` itself is in the prelude. This package adds two functions and the laws.

| Function | Result |
|:---|:---|
| `p.Swap()` | the pair in the other order |
| `p.Map(f, g)` | `f` on the first component, `g` on the second |

| Law | Given | States |
|:---|:---|:---|
| `p.Ext(q, h1, h2)` | `p.fst == q.fst`, `p.snd == q.snd` | `p == q` |
| `prod.MkIff(a, c, b, d)` | | `Prod.Mk(a, b) == Prod.Mk(c, d) <-> a == c && b == d` *simp* |
| `prod.FstMk(a, b)` | | `Prod.Mk(a, b).fst == a` *simp* |
| `prod.SndMk(a, b)` | | `Prod.Mk(a, b).snd == b` *simp* |
| `p.MkFstSnd()` | | `Prod.Mk(p.fst, p.snd) == p` *simp* |
| `prod.SwapMk(a, b)` | | `Prod.Mk(a, b).Swap() == Prod.Mk(b, a)` *simp* |
| `p.SwapSwap()` | | `p.Swap().Swap() == p` *simp* |
| `p.FstSwap()` | | `p.Swap().fst == p.snd` *simp* |
| `p.SndSwap()` | | `p.Swap().snd == p.fst` *simp* |
| `prod.MapMk(a, b, f, g)` | | `Prod.Mk(a, b).Map(f, g) == Prod.Mk(f(a), g(b))` *simp* |
| `p.MapId()` | | `p.Map(func(a A) { a }, func(b B) { b }) == p` *simp* |

For dependent pairs:

| Law | Given | States |
|:---|:---|:---|
| `prod.SigmaExt(s, t, h1, h2)` | `s.fst == t.fst`, `HEq[P(s.fst), s.snd](P(t.fst), t.snd)` | `s == t` |
| `prod.SigmaMkFstSnd(s)` | | `Sigma.Mk[B: P](s.fst, s.snd) == s` *simp* |

### 3.5 subtype

`Subtype[A, p]` is a value of `A` with a proof that it satisfies `p`. Its fields are `Val` and `Property`. Two of them are equal when their values are; the proofs do not matter.

```go
import "std/subtype"

func small(n Nat) Prop { n < 100 }

func seven() subtype.Subtype[Nat, small] { {7, proof { unfold small; decide }} }

#eval seven().Val // 7
```

| Law | Given | States |
|:---|:---|:---|
| `x.Ext(y, h)` | `x.Val == y.Val` | `x == y` |
| `x.ExtIff(y)` | | `x == y <-> x.Val == y.Val` |
| `subtype.ValMk(a, h)` | `p(a)` | `Subtype.Mk[p: p](a, h).Val == a` *simp* |
| `x.MkVal()` | | `Subtype.Mk[p: p](x.Val, x.Property) == x` *simp* |

In your own code, a struct with a proof field and good names often reads better.

### 3.6 fin

`Fin[n]` is a natural number below `n`: the field `Val`, with the proof `IsLt`. It is the type of a safe index. It has decidable equality.

| Function | Result |
|:---|:---|
| a numeral, as `fin.Fin[5](7)` | the number modulo the bound, here `2` |
| `fin.Last(m)` | `m`, the largest value of `Fin[m+1]` |
| `i.Succ()` | `i + 1`, in `Fin[n+1]` |
| `i.CastSucc()` | `i`, in `Fin[n+1]` |

```go
import "std/fin"

#eval fin.Fin[5](7).Val      // 2
#eval fin.Last(3).Succ().Val // 4
```

| Law | Given | States |
|:---|:---|:---|
| `i.Ext(j, h)` | `i.Val == j.Val` | `i == j` |
| `i.ExtIff(j)` | | `i == j <-> i.Val == j.Val` |
| `i.ValLt()` | | `i.Val < n` |
| `i.LeLast()` | | `i.Val <= Last(n).Val` |
| `i.Elim0()` | | `False` |
| `fin.ValMk(k, h)` | `k < n` | `Fin.Mk[n: n](k, h).Val == k` *simp* |
| `fin.ValLast(m)` | | `Last(m).Val == m` *simp* |
| `i.ValSucc()` | | `i.Succ().Val == i.Val + 1` *simp* |
| `i.ValCastSucc()` | | `i.CastSucc().Val == i.Val` *simp* |

`fin.DecEqFin` is the function behind the instance `FinDecidableEq`; numerals come from `FinOfNat`.

## 4. Lists and strings

### 4.1 list

`List[A]` is in the prelude; its functions are here.

![The functions of std/list, on one small list.](figures/std_list.svg)

| Function | Result |
|:---|:---|
| `xs.Length()` | the number of elements |
| `xs.Append(ys)` | `xs` followed by `ys` |
| `xs.Map(f)` | `f` applied to each element |
| `xs.Filter(p)` | the elements that satisfy the test `p` |
| `xs.Foldr(f, z)`, `xs.Foldl(f, z)` | the elements combined with `f`, from the right or from the left |
| `xs.Reverse()` | the elements in reverse order |
| `xs.Take(n)`, `xs.Drop(n)` | the first `n` elements, and the rest |
| `xs.Zip(ys)` | pairs of elements at the same positions |
| `xs.All(p)`, `xs.Any(p)` | whether all, or some, elements satisfy the test `p` |
| `xs.Get(i, h)` | the element at `i`, given a proof `h : i < xs.Length()` |
| `xs.At(i)` | the element at `i : Fin[xs.Length()]` |

And these propositions about lists:

| Name | Meaning |
|:---|:---|
| `list.Mem(a, xs)` | `a` is an element of `xs`; decidable if `==` is |
| `list.Sorted(r, xs)` | `r` holds between each element and every later one |
| `list.Perm(xs, ys)` | `ys` has the same elements in another order; built with `Nil`, `Cons`, `Swap`, `Trans` |

```go
import "std/list"

func sumOf(xs List[Nat]) Nat { xs.Foldr(func(x, acc Nat) { x + acc }, 0) }

#eval sumOf({1, 2, 3, 4})                        // 10
#eval List.Map({1, 2, 3}, func(n Nat) { n * n }) // {1, 4, 9}

theorem Long(xs, ys List[Nat]) xs.Append(ys).Reverse().Length() == xs.Length() + ys.Length() { simp }

theorem In(a Nat, xs, ys List[Nat], h list.Mem(a, ys)) list.Mem(a, xs.Append(ys)) {
    simp
    right
    exact h
}
```

**Append and length:**

| Law | States |
|:---|:---|
| `xs.NilAppend()` | `List.Nil.Append(xs) == xs` *simp* |
| `r.ConsAppend(x, ys)` | `List.Cons(x, r).Append(ys) == List.Cons(x, r.Append(ys))` *simp* |
| `xs.AppendNil()` | `xs.Append(List.Nil) == xs` *simp* |
| `xs.AppendAssoc(ys, zs)` | `xs.Append(ys).Append(zs) == xs.Append(ys.Append(zs))` |
| `list.LengthNil()` | `List.Nil[A: A].Length() == 0` *simp* |
| `r.LengthCons(x)` | `List.Cons(x, r).Length() == r.Length() + 1` *simp* |
| `xs.LengthAppend(ys)` | `xs.Append(ys).Length() == xs.Length() + ys.Length()` *simp* |
| `xs.LengthMap(f)` | `xs.Map(f).Length() == xs.Length()` *simp* |
| `xs.LengthReverse()` | `xs.Reverse().Length() == xs.Length()` *simp* |
| `xs.LengthFilterLe(p)` | `xs.Filter(p).Length() <= xs.Length()` |

**Map, reverse, filter:**

| Law | Given | States |
|:---|:---|:---|
| `list.MapNil(f)` | | `List.Nil.Map(f) == List.Nil` *simp* |
| `r.MapCons(x, f)` | | `List.Cons(x, r).Map(f) == List.Cons(f(x), r.Map(f))` *simp* |
| `xs.MapAppend(ys, f)` | | `xs.Append(ys).Map(f) == xs.Map(f).Append(ys.Map(f))` *simp* |
| `xs.MapMap(f, g)` | | `xs.Map(f).Map(g) == xs.Map(func(x A) { g(f(x)) })` *simp* |
| `xs.MapId()` | | `xs.Map(func(x A) { x }) == xs` *simp* |
| `xs.MapReverse(f)` | | `xs.Reverse().Map(f) == xs.Map(f).Reverse()` *simp* |
| `list.ReverseNil()` | | `List.Nil[A: A].Reverse() == List.Nil` *simp* |
| `xs.ReverseCons(x)` | | `List.Cons(x, xs).Reverse() == xs.Reverse().Append({x})` *simp* |
| `xs.ReverseAppend(ys)` | | `xs.Append(ys).Reverse() == ys.Reverse().Append(xs.Reverse())` *simp* |
| `xs.ReverseReverse()` | | `xs.Reverse().Reverse() == xs` *simp* |
| `list.FilterNil(p)` | | `List.Nil.Filter(p) == List.Nil` *simp* |
| `r.FilterConsTrue(x, p, h)` | `p(x) == true` | `List.Cons(x, r).Filter(p) == List.Cons(x, r.Filter(p))` |
| `r.FilterConsFalse(x, p, h)` | `p(x) == false` | `List.Cons(x, r).Filter(p) == r.Filter(p)` |
| `xs.FilterAppend(ys, p)` | | `xs.Append(ys).Filter(p) == xs.Filter(p).Append(ys.Filter(p))` *simp* |

**Folds:**

| Law | States |
|:---|:---|
| `list.FoldrNil(f, z)` | `List.Nil.Foldr(f, z) == z` *simp* |
| `r.FoldrCons(x, f, z)` | `List.Cons(x, r).Foldr(f, z) == f(x, r.Foldr(f, z))` *simp* |
| `xs.FoldrAppend(ys, f, z)` | `xs.Append(ys).Foldr(f, z) == xs.Foldr(f, ys.Foldr(f, z))` *simp* |
| `list.FoldlNil(f, z)` | `List.Nil.Foldl(f, z) == z` *simp* |
| `r.FoldlCons(x, f, z)` | `List.Cons(x, r).Foldl(f, z) == r.Foldl(f, f(z, x))` *simp* |
| `xs.FoldlAppend(ys, f, z)` | `xs.Append(ys).Foldl(f, z) == ys.Foldl(f, xs.Foldl(f, z))` *simp* |
| `xs.FoldlReverse(f, z)` | `xs.Reverse().Foldl(f, z) == xs.Foldr(func(x A, acc B) { f(acc, x) }, z)` |

**Take, drop, zip:**

| Law | States |
|:---|:---|
| `list.TakeNil(n)` | `List.Nil[A: A].Take(n) == List.Nil` *simp* |
| `xs.TakeZero()` | `xs.Take(0) == List.Nil` *simp* |
| `r.TakeConsSucc(x, n)` | `List.Cons(x, r).Take(n + 1) == List.Cons(x, r.Take(n))` *simp* |
| `xs.LengthTake(n)` | `xs.Take(n).Length() == n.Min(xs.Length())` |
| `list.DropNil(n)` | `List.Nil[A: A].Drop(n) == List.Nil` *simp* |
| `xs.DropZero()` | `xs.Drop(0) == xs` *simp* |
| `r.DropConsSucc(x, n)` | `List.Cons(x, r).Drop(n + 1) == r.Drop(n)` *simp* |
| `xs.LengthDrop(n)` | `xs.Drop(n).Length() == xs.Length() - n` *simp* |
| `xs.TakeAppendDrop(n)` | `xs.Take(n).Append(xs.Drop(n)) == xs` *simp* |
| `list.ZipNil(ys)` | `List.Nil[A: A].Zip(ys) == List.Nil` *simp* |
| `xs.ZipNilRight()` | `xs.Zip(List.Nil[A: B]) == List.Nil` *simp* |
| `r.ZipConsCons(x, y, s)` | `List.Cons(x, r).Zip(List.Cons(y, s)) == List.Cons(Prod.Mk(x, y), r.Zip(s))` *simp* |
| `xs.LengthZip(ys)` | `xs.Zip(ys).Length() == xs.Length().Min(ys.Length())` |

**Get and At.** A `…` stands for a proof that the index is in range:

| Law | Given | States |
|:---|:---|:---|
| `r.GetConsZero(x, h)` | `0 < List.Cons(x, r).Length()` | `List.Cons(x, r).Get(0, h) == x` *simp* |
| `r.GetConsSucc(x, i, h)` | `i + 1 < List.Cons(x, r).Length()` | `List.Cons(x, r).Get(i+1, h) == r.Get(i, h)` *simp* |
| `xs.GetMem(i, h)` | `i < xs.Length()` | `Mem(xs.Get(i, h), xs)` |
| `xs.GetMap(f, i, h)` | `i < xs.Map(f).Length()` | `xs.Map(f).Get(i, h) == f(xs.Get(i, …))` |
| `xs.GetAppendLeft(ys, i, h)` | `i < xs.Length()` | `xs.Append(ys).Get(i, …) == xs.Get(i, h)` |
| `xs.AtEq(i)` | | `xs.At(i) == xs.Get(i.Val, i.IsLt)` |
| `xs.AtMem(i)` | | `Mem(xs.At(i), xs)` |

**Membership:**

| Law | Given | States |
|:---|:---|:---|
| `list.MemNil(a)` | | `!Mem(a, List.Nil)` *simp* |
| `list.MemCons(a, x, r)` | | `Mem(a, List.Cons(x, r)) <-> a == x \|\| Mem(a, r)` *simp* |
| `list.MemConsSelf(a, r)` | | `Mem(a, List.Cons(a, r))` |
| `list.MemConsOf(x, r, h)` | `Mem(a, r)` | `Mem(a, List.Cons(x, r))` |
| `xs.MemAppend(a, ys)` | | `Mem(a, xs.Append(ys)) <-> Mem(a, xs) \|\| Mem(a, ys)` *simp* |
| `xs.MemMap(b, f)` | | `Mem(b, xs.Map(f)) <-> exists(a A) Mem(a, xs) && f(a) == b` |
| `xs.MemMapOf(f, h)` | `Mem(a, xs)` | `Mem(f(a), xs.Map(f))` |
| `xs.MemFilter(a, p)` | | `Mem(a, xs.Filter(p)) <-> Mem(a, xs) && p(a) == true` *simp* |
| `xs.MemReverse(a)` | | `Mem(a, xs.Reverse()) <-> Mem(a, xs)` *simp* |

**All and Any:**

| Law | States |
|:---|:---|
| `list.AllNil(p)` | `List.Nil.All(p) == true` *simp* |
| `r.AllCons(x, p)` | `List.Cons(x, r).All(p) == and(p(x), r.All(p))` *simp* |
| `xs.AllIff(p)` | `xs.All(p) == true <-> forall(x A) Mem(x, xs) -> p(x) == true` |
| `list.AnyNil(p)` | `List.Nil.Any(p) == false` *simp* |
| `r.AnyCons(x, p)` | `List.Cons(x, r).Any(p) == or(p(x), r.Any(p))` *simp* |
| `xs.AnyIff(p)` | `xs.Any(p) == true <-> exists(x A) Mem(x, xs) && p(x) == true` |

**Sorted lists:**

| Law | Given | States |
|:---|:---|:---|
| `list.SortedNil(r)` | | `Sorted(r, List.Nil)` |
| `list.SortedSingle(r, x)` | | `Sorted(r, {x})` |
| `list.SortedCons(r, x, t)` | | `Sorted(r, List.Cons(x, t)) <-> (forall(y A) Mem(y, t) -> r(x, y)) && Sorted(r, t)` *simp* |
| `list.SortedConsOf(x, t, h1, h2)` | `forall(y A) Mem(y, t) -> r(x, y)`, `Sorted(r, t)` | `Sorted(r, List.Cons(x, t))` |
| `list.SortedHead(h, y, m)` | `Sorted(r, List.Cons(x, t))`, `Mem(y, t)` | `r(x, y)` |
| `list.SortedTail(h)` | `Sorted(r, List.Cons(x, t))` | `Sorted(r, t)` |
| `list.SortedImp(f, l, h)` | `forall(a, b A) r(a, b) -> s(a, b)`, `Sorted(r, l)` | `Sorted(s, l)` |

**Permutations:**

| Law | Given | States |
|:---|:---|:---|
| `list.PermRefl(l)` | | `Perm(l, l)` |
| `h.Symm()` | `Perm(l1, l2)` | `Perm(l2, l1)` |
| `h.LengthEq()` | `Perm(l1, l2)` | `l1.Length() == l2.Length()` |
| `h.MemIff(a)` | `Perm(l1, l2)` | `Mem(a, l1) <-> Mem(a, l2)` |
| `h.MemOf(a, m)` | `Perm(l1, l2)`, `Mem(a, l1)` | `Mem(a, l2)` |
| `h.AppendRight(l)` | `Perm(l1, l2)` | `Perm(l1.Append(l), l2.Append(l))` |
| `l.PermAppendLeft(h)` | `Perm(l1, l2)` | `Perm(l.Append(l1), l.Append(l2))` |
| `l.PermAppendSingle(x)` | | `Perm(l.Append({x}), List.Cons(x, l))` |
| `l.PermReverse()` | | `Perm(l.Reverse(), l)` |

`list.DecMem` is the function behind the instance `MemDecidable`, and `Nat.SuccMinSucc` is a step of `LengthTake`. A verified sort is in [`examples/exercises/sort.math`](../examples/exercises/sort.math).

### 4.2 strings

A `String` holds a `List[Char]` in its field `data`, so its functions and laws come from `list`.

| Function | Result |
|:---|:---|
| `s.Length()` | the number of characters |
| `s.Append(t)` | `s` followed by `t` |
| `strings.OfList(cs)` | the string of a list of characters |
| `c.ToNat()` | the code point of a character |

```go
import _ "std/strings"

#eval "ab".Append("c") // "abc"
#eval 'A'.ToNat()      // 65
```

| Law | Given | States |
|:---|:---|:---|
| `s.Ext(t, h)` | `s.data == t.data` | `s == t` |
| `s.AppendAssoc(t, r)` | | `s.Append(t).Append(r) == s.Append(t.Append(r))` |
| `s.AppendEmpty()` | | `s.Append("") == s` *simp* |
| `s.EmptyAppend()` | | `String.Append("", s) == s` *simp* |
| `strings.LengthEmpty()` | | `String.Length("") == 0` *simp* |
| `s.LengthAppend(t)` | | `s.Append(t).Length() == s.Length() + t.Length()` *simp* |
| `strings.DataOfList(cs)` | | `OfList(cs).data == cs` *simp* |
| `s.OfListData()` | | `OfList(s.data) == s` *simp* |
| `s.DataAppend(t)` | | `s.Append(t).data == s.data.Append(t.data)` *simp* |
| `c.Ext(d, h)` | `c.val == d.val` | `c == d` |
| `strings.ToNatOfNat(n)` | | `Char.OfNat(n).ToNat() == n` *simp* |

## 5. Order

The package `order` states what an order is, as three classes, and proves laws that hold in all of them.

![The three classes of std/order.](figures/std_order.svg)

| Class | Members |
|:---|:---|
| `Preorder[A]` | `<=` and `<`; `LeRefl(a)`, `LeTrans(a, b, c, h1, h2)`; `LtIffLeNotLe(a, b)`: `a < b <-> a <= b && !(b <= a)` |
| `PartialOrder[A]` | adds `LeAntisymm(a, b, h1, h2)`: `a <= b` and `b <= a` give `a == b` |
| `LinearOrder[A]` | adds `LeTotal(a, b)`: `a <= b \|\| b <= a`; and `DecLe(a, b)`, which decides `a <= b` |

`Nat`, `Int`, and `Bool` (with `false < true`) are linear orders. On `Nat` and `Int` alone, `omega` is simpler; use `order` to write code for any ordered type.

```go
import "std/order"

func clamp[A order.LinearOrder](lo, hi, x A) A { order.Max(lo, order.Min(hi, x)) }

#eval clamp(10, 20, 35) // 20

theorem AtLeast[A order.LinearOrder](lo, hi, x A) lo <= clamp(lo, hi, x) { exact order.LeMaxLeft(_, _) }
```

**In a preorder:**

| Law | Given | States |
|:---|:---|:---|
| `order.LeOfEq(a, b, h)` | `a == b` | `a <= b` |
| `order.LeOfLt(a, b, h)` | `a < b` | `a <= b` |
| `order.LtIrrefl(a)` | | `!(a < a)` |
| `order.LtTrans(a, b, c, h1, h2)` | `a < b`, `b < c` | `a < c` |
| `order.LtOfLtOfLe(a, b, c, h1, h2)` | `a < b`, `b <= c` | `a < c` |
| `order.LtOfLeOfLt(a, b, c, h1, h2)` | `a <= b`, `b < c` | `a < c` |
| `order.LtAsymm(a, b, h)` | `a < b` | `!(b < a)` |
| `order.NotLeOfLt(a, b, h)` | `a < b` | `!(b <= a)` |
| `order.LtOfLeOfNotLe(a, b, h1, h2)` | `a <= b`, `!(b <= a)` | `a < b` |

`calc` chains `<=`, `<`, and `==` in every preorder, by the instances `LeLeTrans`, `LtLeTrans`, `LeLtTrans`, and `LtLtTrans`.

**In a partial order:**

| Law | Given | States |
|:---|:---|:---|
| `order.LeAntisymmIff(a, b)` | | `a == b <-> a <= b && b <= a` |
| `order.LtOfLeOfNe(a, b, h1, h2)` | `a <= b`, `a != b` | `a < b` |

**In a linear order:**

| Law | Given | States |
|:---|:---|:---|
| `order.LtTrichotomy(a, b)` | | `a < b \|\| a == b \|\| b < a` |
| `order.LeIffLtOrEq(a, b)` | | `a <= b <-> a < b \|\| a == b` |
| `order.LtOfNotLe(a, b, h)` | `!(a <= b)` | `b < a` |
| `order.NotLeIff(a, b)` | | `!(a <= b) <-> b < a` |
| `order.NotLtIff(a, b)` | | `!(a < b) <-> b <= a` |

**Smaller and larger.** `order.Min(a, b)` and `order.Max(a, b)` work in any linear order:

| Law | Given | States |
|:---|:---|:---|
| `order.MinLeLeft(a, b)` | | `Min(a, b) <= a` |
| `order.MinLeRight(a, b)` | | `Min(a, b) <= b` |
| `order.LeMin(a, b, c, h1, h2)` | `c <= a`, `c <= b` | `c <= Min(a, b)` |
| `order.MinEqLeft(a, b, h)` | `a <= b` | `Min(a, b) == a` |
| `order.MinEqRight(a, b, h)` | `b <= a` | `Min(a, b) == b` |
| `order.MinComm(a, b)` | | `Min(a, b) == Min(b, a)` |
| `order.MinSelf(a)` | | `Min(a, a) == a` *simp* |
| `order.LeMaxLeft(a, b)` | | `a <= Max(a, b)` |
| `order.LeMaxRight(a, b)` | | `b <= Max(a, b)` |
| `order.MaxLe(a, b, c, h1, h2)` | `a <= c`, `b <= c` | `Max(a, b) <= c` |
| `order.MaxEqLeft(a, b, h)` | `b <= a` | `Max(a, b) == a` |
| `order.MaxEqRight(a, b, h)` | `a <= b` | `Max(a, b) == b` |
| `order.MaxComm(a, b)` | | `Max(a, b) == Max(b, a)` |
| `order.MaxSelf(a)` | | `Max(a, a) == a` *simp* |
| `order.NatMin(a, b)` | | `Min(a, b) == a.Min(b)` |
| `order.NatMax(a, b)` | | `Max(a, b) == a.Max(b)` |
| `order.BoolMin(a, b)` | | `Min(a, b) == and(a, b)` |
| `order.BoolMax(a, b)` | | `Max(a, b) == or(a, b)` |

**Instances:** `NatPreorder`, `NatPartialOrder`, `NatLinearOrder`, and the same for `Int` (`IntPreorder`, `IntPartialOrder`, `IntLinearOrder`) and `Bool` (`BoolPreorder`, `BoolPartialOrder`, `BoolLinearOrder`), with `BoolLE` and `BoolLT`. `DecLeOfLinearOrder` makes `<=` decidable in every linear order.

## 6. Numbers

### 6.1 nat

Number theory on `Nat`. The laws of `+`, `*`, `-`, and `<=` are in the prelude.

| Function | Result |
|:---|:---|
| `nat.Dvd(a, b)` | the proposition that `a` divides `b`; decidable. It has no operator: `\|` is a bitwise or |
| `nat.Gcd(a, b)`, `nat.Lcm(a, b)` | the greatest common divisor, the least common multiple |
| `nat.Prime(p)` | the proposition that `p` is prime; decidable, by trial of every smaller number |
| `nat.Factorial(n)` | `1 * 2 * … * n` |
| `x.NatAbs()` | the absolute value of an `Int`, as a `Nat` |
| `nat.IntGcd(a, b)` | the `Gcd` of the absolute values of two `Int`s |

```go
import "std/nat"

#eval nat.Lcm(4, 6)    // 12
#eval nat.Factorial(5) // 120
#eval Int.NatAbs(-7)   // 7

theorem Is97Prime() nat.Prime(97) { decide }

theorem Common(d, a, b Nat, ha nat.Dvd(d, a), hb nat.Dvd(d, b)) nat.Dvd(d, a+b) { exact nat.DvdAdd(ha, hb) }
```

**Divisibility:**

| Law | Given | States |
|:---|:---|:---|
| `nat.DvdIntro(a, k)` | | `Dvd(a, a*k)` |
| `nat.DvdRefl(a)` | | `Dvd(a, a)` |
| `nat.DvdTrans(h1, h2)` | `Dvd(a, b)`, `Dvd(b, c)` | `Dvd(a, c)` |
| `nat.DvdAntisymm(h1, h2)` | `Dvd(a, b)`, `Dvd(b, a)` | `a == b` |
| `nat.DvdZero(a)` | | `Dvd(a, 0)` |
| `nat.ZeroDvd(h)` | `Dvd(0, a)` | `a == 0` |
| `nat.OneDvd(a)` | | `Dvd(1, a)` |
| `nat.DvdOne(h)` | `Dvd(a, 1)` | `a == 1` |
| `nat.DvdMulLeft(a, b)` | | `Dvd(a, b*a)` |
| `nat.DvdMulRight(a, b)` | | `Dvd(a, a*b)` |
| `nat.DvdMul(h, c)` | `Dvd(a, b)` | `Dvd(a, b*c)` |
| `nat.DvdAdd(h1, h2)` | `Dvd(a, b)`, `Dvd(a, c)` | `Dvd(a, b+c)` |
| `nat.DvdSub(h1, h2)` | `Dvd(a, b)`, `Dvd(a, c)` | `Dvd(a, b-c)` |
| `nat.DvdAddRight(h1, h2)` | `Dvd(a, b)`, `Dvd(a, b+c)` | `Dvd(a, c)` |
| `nat.DvdLe(h, hb)` | `Dvd(a, b)`, `0 < b` | `a <= b` |
| `nat.DvdIffMod(a, b)` | | `Dvd(a, b) <-> b % a == 0` |
| `b.ModEqZeroOfDvd(h)` | `Dvd(a, b)` | `b % a == 0` |
| `b.DvdOfModEqZero(a, h)` | `b % a == 0` | `Dvd(a, b)` |
| `a.MulDivCancel(h)` | `Dvd(a, b)` | `a * (b/a) == b` |

**Greatest common divisor:**

![The greatest common divisor, on 12 and 18.](figures/std_gcd.svg)

| Law | Given | States |
|:---|:---|:---|
| `nat.GcdDvdLeft(a, b)` | | `Dvd(Gcd(a, b), a)` |
| `nat.GcdDvdRight(a, b)` | | `Dvd(Gcd(a, b), b)` |
| `nat.GcdDvd(a, b)` | | `Dvd(Gcd(a, b), a) && Dvd(Gcd(a, b), b)` |
| `nat.DvdGcd(a, b, h1, h2)` | `Dvd(c, a)`, `Dvd(c, b)` | `Dvd(c, Gcd(a, b))` |
| `nat.GcdComm(a, b)` | | `Gcd(a, b) == Gcd(b, a)` |
| `nat.GcdSelf(a)` | | `Gcd(a, a) == a` |
| `nat.GcdZeroLeft(b)` | | `Gcd(0, b) == b` |
| `nat.GcdZeroRight(a)` | | `Gcd(a, 0) == a` |
| `nat.GcdOneLeft(a)` | | `Gcd(1, a) == 1` |
| `nat.GcdRec(a, b, h)` | `b != 0` | `Gcd(a, b) == Gcd(b, a%b)` |
| `nat.GcdMulLeft(c, a, b)` | | `Gcd(c*a, c*b) == c * Gcd(a, b)` |
| `nat.GcdMulLcm(a, b)` | | `Gcd(a, b) * Lcm(a, b) == a * b` |
| `nat.GcdDivGcd(a, b, h)` | `0 < Gcd(a, b)` | `Gcd(a/Gcd(a, b), b/Gcd(a, b)) == 1` |
| `nat.CoprimeDvd(hab, h)` | `Gcd(b, a) == 1`, `Dvd(b, a*d)` | `Dvd(b, d)` |

`CoprimeDvd` is Euclid's lemma. Two numbers are *coprime* when their `Gcd` is 1.

**Primes and factorials.** `ExistsPrimeGe` says that there are infinitely many primes:

| Law | Given | States |
|:---|:---|:---|
| `nat.TwoPrime()` | | `Prime(2)` |
| `p.TwoLe(h)` | `Prime(p)` | `2 <= p` |
| `p.PrimePos(h)` | `Prime(p)` | `0 < p` |
| `nat.PrimeIff(p)` | | `Prime(p) <-> 2 <= p && forall(m Nat) m < p -> m < 2 \|\| !Dvd(m, p)` |
| `nat.ExistsPrimeDvd(n, h)` | `2 <= n` | `exists(p Nat) Prime(p) && Dvd(p, n)` |
| `nat.ExistsPrimeGe(n)` | | `exists(p Nat) p >= n && Prime(p)` |
| `nat.FactorialPos(n)` | | `0 < Factorial(n)` |
| `nat.DvdFactorial(m, n, h1, h2)` | `1 <= m`, `m <= n` | `Dvd(m, Factorial(n))` |

**Powers:**

| Law | Given | States |
|:---|:---|:---|
| `a.PowZero()` | | `a^0 == 1` *simp* |
| `a.PowOne()` | | `a^1 == a` *simp* |
| `a.PowSucc(n)` | | `a^(n+1) == a^n * a` |
| `nat.OnePow(n)` | | `1^n == 1` *simp* |
| `nat.ZeroPow(n, h)` | `0 < n` | `0^n == 0` |
| `a.PowAdd(m, n)` | | `a^(m+n) == a^m * a^n` |
| `a.PowMul(m, n)` | | `a^(m*n) == (a^m)^n` |
| `a.MulPow(b, n)` | | `(a * b)^n == a^n * b^n` |
| `a.PowPos(n, h)` | `0 < a` | `0 < a^n` |
| `a.PowLePowLeft(b, n, h)` | `a <= b` | `a^n <= b^n` |
| `a.PowLePowRight(m, n, ha, h)` | `1 <= a`, `m <= n` | `a^m <= a^n` |
| `a.DvdPow(n, h)` | `0 < n` | `Dvd(a, a^n)` |

**Products, quotients, absolute values:**

| Law | Given | States |
|:---|:---|:---|
| `k.MulLeMulLeft(n, m, h)` | `n <= m` | `k * n <= k * m` |
| `k.MulLeMulRight(n, m, h)` | `n <= m` | `n * k <= m * k` |
| `nat.MulLeftCancel(n, a, b, hn, h)` | `0 < n`, `n * a == n * b` | `a == b` |
| `n.MulSub(m, k)` | | `n*(m-k) == n*m - n*k` |
| `b.DivModUnique(a, q, r, h1, h2)` | `b == a*q + r`, `r < a` | `q == b / a && r == b % a` |
| `a.ModEqSub(b)` | | `a%b == a - b*(a/b)` |
| `nat.MulModMul(c, a, b, hc, hb)` | `0 < c`, `0 < b` | `(c * a) % (c*b) == c * (a%b)` |
| `a.NatAbsNeg()` | | `(-a).NatAbs() == a.NatAbs()` |
| `a.NatAbsMulNat(k)` | | `(a * Int.OfNat(k)).NatAbs() == a.NatAbs() * k` |

**Bounded quantifiers.** To check a property of every number below a bound is a finite task. `nat.DecForallLt(n, q, d)` decides `forall(m Nat) m < n -> q(m)`, where `d` decides each `q(m)`.

| Law | Given | States |
|:---|:---|:---|
| `nat.ExistsNotOfNotForallLt(n, q, d, h)` | `!(forall(m Nat) m < n -> q(m))` | `exists(m Nat) m < n && !q(m)` |
| `nat.ExistsImp(f, h)` | `forall(m Nat) p(m) -> q(m)`, `exists(m Nat) p(m)` | `exists(m Nat) q(m)` |

The instances are `DvdDecidable` and `PrimeDecidable`.

### 6.2 rat

`Rat` is the type of rational numbers. A value is a fraction in lowest terms, with a positive denominator, so equal numbers are equal values, and `==` can be computed.

| Field | Meaning |
|:---|:---|
| `Num`, an `Int` | the numerator |
| `Den`, a `Nat` | the denominator |
| `DenPos`, `Reduced` | proofs that `Den` is positive, and that the fraction is reduced |

| Function | Result |
|:---|:---|
| `rat.Frac(n, d)` | the fraction `n/d` of two `Int`s, reduced; `0` if `d` is `0` |
| `rat.Rat(n)` | an integer or a natural number as a rational; also `rat.OfInt(n)` and `rat.OfNatRat(n)` |
| `x + y`, `x - y`, `-x`, `x * y`, `x / y`, `x ^ n` | arithmetic; `x / 0` is `0`. The functions are `Rat.Add`, `Rat.Sub`, `Rat.Neg`, `Rat.Mul`, `Rat.Div`, `Rat.Pow` |
| `x <= y`, `x < y`, `x == y` | comparisons, all decidable. The orders are `Rat.Le` and `Rat.Lt` |
| `x.Inv()` | `1 / x`; `0` for `0` |
| `x.Abs()` | the absolute value |
| `x.Floor()`, `x.Ceil()` | the nearest integer below, and above |
| `rat.MkRat(n, d, h)` | `n/d` for a `Nat` `d`, given a proof `h : 0 < d` |

```go
import "std/rat"

#eval rat.Frac(6, -4)             // -3/2
#eval rat.Rat(1)/3 + rat.Rat(1)/6 // 1/2
#eval rat.Frac(-7, 2).Floor()     // -4

theorem Square(x, y rat.Rat) (x + y)^2 == x^2 + 2*x*y + y^2 { ring }

theorem Mean(x, y rat.Rat, h x < y) x < (x+y) / 2 { linarith }
```

`Rat` is a `LinearOrderedField` (Prelude §9), so `ring` and `linarith` work on it. **Use them** rather than the laws below, which they are built on:

| Law | Given | States |
|:---|:---|:---|
| `x.AddComm(y)` | | `x + y == y + x` |
| `x.AddAssoc(y, z)` | | `x + y + z == x + (y+z)` |
| `x.ZeroAdd()` | | `0 + x == x` |
| `x.AddNeg()` | | `x + -x == 0` |
| `x.MulComm(y)` | | `x * y == y * x` |
| `x.MulAssoc(y, z)` | | `x * y * z == x * (y*z)` |
| `x.OneMul()` | | `1 * x == x` |
| `x.ZeroMul()` | | `0 * x == 0` |
| `x.LeftDistrib(y, z)` | | `x*(y+z) == x*y + x*z` |
| `x.MulInv(h)` | `x != 0` | `x * x.Inv() == 1` |
| `rat.InvZero()` | | `Rat(0).Inv() == 0` |
| `rat.ZeroNeOne()` | | `Rat(0) != 1` |
| `rat.OfNatSuccRat(n)` | | `Rat(OfNat.ofNat(n + 1)) == Rat(OfNat.ofNat(n)) + 1` |

**Order and rounding:**

| Law | Given | States |
|:---|:---|:---|
| `x.LeRefl()` | | `x <= x` |
| `x.LeTrans(y, z, h1, h2)` | `x <= y`, `y <= z` | `x <= z` |
| `x.LeAntisymm(y, h1, h2)` | `x <= y`, `y <= x` | `x == y` |
| `x.LeTotal(y)` | | `x <= y \|\| y <= x` |
| `x.LeOrLt(y)` | | `x <= y \|\| y < x` |
| `x.LtIffLe(y)` | | `x < y <-> x <= y && x != y` |
| `x.AddLeAdd(y, z, h)` | `x <= y` | `x + z <= y + z` |
| `x.MulPos(y, hx, hy)` | `0 < x`, `0 < y` | `0 < x * y` |
| `rat.ZeroLtOne()` | | `Rat(0) < 1` |
| `x.FloorLe()` | | `OfInt(x.Floor()) <= x` |
| `x.LtFloorAddOne()` | | `x < OfInt(x.Floor()+1)` |

**Fractions.** To prove something new about `Rat`, turn it into a statement about integers:

| Law | Given | States |
|:---|:---|:---|
| `rat.Ext(x, y, h)` | `x.Num * Int.OfNat(y.Den) == y.Num * Int.OfNat(x.Den)` | `x == y` |
| `x.Repr()` | | `x == MkRat(x.Num, x.Den, x.DenPos)` |
| `rat.MkRatEq(n1, d1, h1, n2, d2, h2, h)` | `0 < d1`, `0 < d2`, `n1 * Int.OfNat(d2) == n2 * Int.OfNat(d1)` | `MkRat(n1, d1, h1) == MkRat(n2, d2, h2)` |
| `rat.MkRatCross(n, d, hd)` | `0 < d` | `MkRat(n, d, hd).Num * Int.OfNat(d) == n * Int.OfNat(MkRat(n, d, hd).Den)` |
| `rat.AddMk(n1, d1, h1, n2, d2, h2)` | `0 < d1`, `0 < d2` | `MkRat(n1, d1, h1) + MkRat(n2, d2, h2) == MkRat(n1*Int.OfNat(d2)+n2*Int.OfNat(d1), d1*d2, NatMulPos(d1, d2, h1, h2))` |
| `rat.MulMk(n1, d1, h1, n2, d2, h2)` | `0 < d1`, `0 < d2` | `MkRat(n1, d1, h1) * MkRat(n2, d2, h2) == MkRat(n1*n2, d1*d2, NatMulPos(d1, d2, h1, h2))` |
| `rat.NegMk(n, d, h)` | `0 < d` | `-MkRat(n, d, h) == MkRat(-n, d, h)` |
| `rat.OfNatMk(n)` | | `Rat(OfNat.ofNat(n)) == MkRat(Int.OfNat(n), 1, OnePos)` |
| `rat.LeMk(n1, d1, h1, n2, d2, h2)` | `0 < d1`, `0 < d2` | `MkRat(n1, d1, h1) <= MkRat(n2, d2, h2) <-> n1 * Int.OfNat(d2) <= n2 * Int.OfNat(d1)` |
| `rat.LtMk(n1, d1, h1, n2, d2, h2)` | `0 < d1`, `0 < d2` | `MkRat(n1, d1, h1) < MkRat(n2, d2, h2) <-> n1 * Int.OfNat(d2) < n2 * Int.OfNat(d1)` |
| `x.EqZero(h)` | `x.Num == 0` | `x == 0` |

**Division of integers.** These serve fractions, but you may use them:

| Function | Result |
|:---|:---|
| `a.DivNat(g)` | an `Int` divided by a `Nat`, rounded towards zero |
| `a.FloorDiv(d)` | the same, rounded down, for a positive `d` |

| Law | Given | States |
|:---|:---|:---|
| `a.MulDivNat(g, h)` | `nat.Dvd(g, a.NatAbs())` | `Int.OfNat(g) * a.DivNat(g) == a` |
| `a.NatAbsDivNat(g)` | | `a.DivNat(g).NatAbs() == a.NatAbs() / g` |
| `a.FloorDivBounds(d, hd)` | `0 < d` | `a.FloorDiv(d) * Int.OfNat(d) <= a && a < (a.FloorDiv(d)+1) * Int.OfNat(d)` |

**Facts about integers** used in the proofs:

| Law | Given | States |
|:---|:---|:---|
| `rat.IntMulEqZero(a, b, h)` | `a * b == 0` | `a == 0 \|\| b == 0` |
| `rat.IntMulRightCancel(a, b, k, hk, h)` | `0 < k`, `a * Int.OfNat(k) == b * Int.OfNat(k)` | `a == b` |
| `rat.IntMulPos(a, b, ha, hb)` | `0 < a`, `0 < b` | `0 < a * b` |
| `rat.IntMulLeMul(a, b, k, h)` | `a <= b` | `a * Int.OfNat(k) <= b * Int.OfNat(k)` |
| `rat.IntLeOfMulLe(a, b, k, hk, h)` | `0 < k`, `a * Int.OfNat(k) <= b * Int.OfNat(k)` | `a <= b` |
| `rat.IntMulLtMul(a, b, k, hk, h)` | `0 < k`, `a < b` | `a * Int.OfNat(k) < b * Int.OfNat(k)` |
| `rat.IntLtOfMulLt(a, b, k, h)` | `a * Int.OfNat(k) < b * Int.OfNat(k)` | `a < b` |
| `rat.NatMulPos(a, b, ha, hb)` | `0 < a`, `0 < b` | `0 < a * b` |
| `rat.NatAbsPos(a, h)` | `a != 0` | `0 < a.NatAbs()` |
| `a.OfNatNatAbsPos(h)` | `0 < a` | `Int.OfNat(a.NatAbs()) == a` |
| `a.OfNatNatAbsNeg(h)` | `a < 0` | `Int.OfNat(a.NatAbs()) == -a` |
| `rat.NegSuccEq(k)` | | `Int.NegSucc(k) == -Int.OfNat(k) - 1` |
| `rat.CastMul(a, b)` | | `Int.OfNat(a * b) == Int.OfNat(a) * Int.OfNat(b)` |

The rest are steps on the way: `GcdPos`, `DenPosOf`, and `ReducedOf`, which show that `MkRat` gives a valid fraction, and `OnePos`.

**Instances:** `RatAdd`, `RatSub`, `RatNeg`, `RatMul`, `RatDiv`, `RatPow`, `RatOfNat`, `RatLE`, `RatLT`, `RatDecLe`, `RatDecLt`; the coercions `NatToRat` and `IntToRat`; and `RatCommRing`, `RatField`, `RatLinearOrderedField`.

## 7. Sets

In the package `set`, a `Set[A]` is a predicate on `A`, in the field `Pred`. A set may be infinite, and has no size or list of elements.

| Name | Meaning |
|:---|:---|
| `set.Set[A]{p}` | the values that satisfy `p` |
| `s.Has(x)` | `x` is in `s` |
| `set.Empty()`, `set.Univ()` | no values, all values |
| `s.Union(t)`, `s.Inter(t)` | in either, in both |
| `s.Diff(t)`, `s.Compl()` | in `s` but not in `t`, not in `s` |
| `s.Subset(t)` | every element of `s` is in `t` |

To prove two sets equal, use `Ext`, then prove that they have the same elements:

```go
import "std/set"

func big() set.Set[Nat] { set.Set[Nat]{func(n Nat) { n > 100 }} }

theorem HasBig() big().Has(200) { decide }

theorem Absorb(s, t set.Set[Nat]) s.Union(s.Inter(t)) == s {
    apply s.Union(s.Inter(t)).Ext(s)
    intro x
    simp
    constructor
    {
        intro h
        cases h {
        case Inl(a): exact a
        case Inr(b): exact b.left
        }
    }
    intro h
    left
    exact h
}
```

| Law | Given | States |
|:---|:---|:---|
| `s.Ext(t, h)` | `forall(x A) s.Has(x) <-> t.Has(x)` | `s == t` |
| `s.ExtIff(t)` | | `s == t <-> forall(x A) s.Has(x) <-> t.Has(x)` |

**Membership:**

| Law | States |
|:---|:---|
| `set.HasMk(p, x)` | `Set[A]{p}.Has(x) <-> p(x)` *simp* |
| `set.HasEmpty(x)` | `!Empty[A: A]().Has(x)` *simp* |
| `set.HasUniv(x)` | `Univ[A: A]().Has(x)` *simp* |
| `s.HasUnion(t, x)` | `s.Union(t).Has(x) <-> s.Has(x) \|\| t.Has(x)` *simp* |
| `s.HasInter(t, x)` | `s.Inter(t).Has(x) <-> s.Has(x) && t.Has(x)` *simp* |
| `s.HasDiff(t, x)` | `s.Diff(t).Has(x) <-> s.Has(x) && !t.Has(x)` *simp* |
| `s.HasCompl(x)` | `s.Compl().Has(x) <-> !s.Has(x)` *simp* |

**Subsets:**

| Law | Given | States |
|:---|:---|:---|
| `s.SubsetRefl()` | | `s.Subset(s)` |
| `s.SubsetTrans(t, r, h1, h2)` | `s.Subset(t)`, `t.Subset(r)` | `s.Subset(r)` |
| `s.SubsetAntisymm(t, h1, h2)` | `s.Subset(t)`, `t.Subset(s)` | `s == t` |
| `s.EmptySubset()` | | `Empty[A: A]().Subset(s)` |
| `s.SubsetUniv()` | | `s.Subset(Univ())` |
| `s.InterSubsetLeft(t)` | | `s.Inter(t).Subset(s)` |
| `s.InterSubsetRight(t)` | | `s.Inter(t).Subset(t)` |
| `s.SubsetUnionLeft(t)` | | `s.Subset(s.Union(t))` |
| `s.SubsetUnionRight(t)` | | `t.Subset(s.Union(t))` |

**Operations:**

| Law | States |
|:---|:---|
| `s.UnionComm(t)` | `s.Union(t) == t.Union(s)` |
| `s.UnionAssoc(t, r)` | `s.Union(t).Union(r) == s.Union(t.Union(r))` |
| `s.UnionSelf()` | `s.Union(s) == s` *simp* |
| `s.UnionEmpty()` | `s.Union(Empty()) == s` *simp* |
| `s.InterComm(t)` | `s.Inter(t) == t.Inter(s)` |
| `s.InterAssoc(t, r)` | `s.Inter(t).Inter(r) == s.Inter(t.Inter(r))` |
| `s.InterSelf()` | `s.Inter(s) == s` *simp* |
| `s.InterUniv()` | `s.Inter(Univ()) == s` *simp* |
| `s.InterUnionDistrib(t, r)` | `s.Inter(t.Union(r)) == s.Inter(t).Union(s.Inter(r))` |
| `s.UnionInterDistrib(t, r)` | `s.Union(t.Inter(r)) == s.Union(t).Inter(s.Union(r))` |
| `s.ComplUnion(t)` | `s.Union(t).Compl() == s.Compl().Inter(t.Compl())` |
| `s.ComplInterSuperset(t)` | `s.Compl().Union(t.Compl()).Subset(s.Inter(t).Compl())` |

The equation for the complement of an intersection needs excluded middle, from `classical`.

## 8. Algebra

The package `algebra` has the classes of abstract algebra. Unlike the prelude's `CommRing`, they do not assume that multiplication is commutative, and they name their operations instead of using operators.

![The classes of std/algebra.](figures/std_algebra.svg)

**With one operation:**

| Class | Members |
|:---|:---|
| `Semigroup[M]` | `Op(a, b)`; `OpAssoc(a, b, c)`: `Op(Op(a, b), c) == Op(a, Op(b, c))` |
| `Monoid[M]` | adds `Unit`; `UnitOp(a)`: `Op(Unit, a) == a`; `OpUnit(a)`: `Op(a, Unit) == a` |
| `CommMonoid[M]` | adds `OpComm(a, b)`: `Op(a, b) == Op(b, a)` |
| `Group[M]` | adds `Inv(a)`; `InvOp(a)`: `Op(Inv(a), a) == Unit` |
| `CommGroup[M]` | a `Group` that is a `CommMonoid` |

**With two operations:**

| Class | Members |
|:---|:---|
| `Semiring[R]` | `Zero`, `One`, `Plus(a, b)`, `Times(a, b)` |
| | addition: `PlusAssoc`, `PlusComm`, `ZeroPlus` |
| | multiplication: `TimesAssoc`, `OneTimes`, `TimesOne`, `ZeroTimes`, `TimesZero` |
| | both: `LeftDistrib`, `RightDistrib` |
| `Ring[R]` | adds `Negate(a)`; `NegatePlus(a)`: `Plus(Negate(a), a) == Zero` |

`algebra.Npow(x, n)` applies the operation of a monoid `n` times, starting from `Unit`.

```go
import "std/algebra"

theorem CancelLeft[G algebra.Group](a, b G) algebra.Op(algebra.Inv(a), algebra.Op(a, b)) == b {
    rewrite algebra.OpAssoc(algebra.Inv(a), a, b).Symm(), algebra.InvOp(a), algebra.UnitOp(b)
}

#eval algebra.Npow(2, 5) // 10
```

The last result is 10, not 32, because the monoid on `Nat` is addition.

| Law | Given | States |
|:---|:---|:---|
| `algebra.UnitUnique(e, h)` | `forall(a M) Op(e, a) == a` | `e == Unit` |
| `algebra.OpInv(a)` | | `Op(a, Inv(a)) == Unit` |
| `algebra.NpowZero(x)` | | `Npow(x, 0) == Unit` |
| `algebra.NpowOne(x)` | | `Npow(x, 1) == x` |
| `algebra.NpowAdd(x, m, n)` | | `Npow(x, m+n) == Op(Npow(x, m), Npow(x, n))` |
| `algebra.PlusZero(a)` | | `Plus(a, Zero) == a` |

**Instances:**

- **`Nat`, by addition:** `NatAddSemigroup`, `NatAddMonoid`, `NatAddCommMonoid`.
- **`Int`, by addition:** `IntAddSemigroup`, `IntAddMonoid`, `IntAddCommMonoid`, `IntAddGroup`, `IntAddCommGroup`.
- **From the prelude:** every `CommSemiring` is a `Semiring` (`CommSemiringSemiring`), and every `CommRing` is a `Ring` (`CommRingRing`). So `Nat`, `Int`, and `Rat` have them too.

**Which classes to use.** If multiplication commutes, use the prelude's `CommSemiring` and `CommRing`: you can write operators, and `ring` proves equations. For anything else, use these.

## 9. Adding to the library

The rules for new definitions and lemmas, their names, `@simp`, and axioms are in [std/README.md](../std/README.md).
