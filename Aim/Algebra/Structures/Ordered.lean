/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Monoid
import Aim.Algebra.Structures.Semiring
import Aim.OrderTheory.Orders.PartialOrder

/-!
# Ordered structures

"Ordered" is an adjective. A structure with an order is ordered when the
order agrees with its operations, and that agreement is a class of its own,
taken beside the structure and the order. An ordered abelian group is three
things:

    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]

This is how Mathlib writes it, and the three names are Mathlib's. There is
no class `OrderedAddCommGroup`.

| Class | Asks for | Law |
|---|---|---|
| `IsOrderedAddMonoid` | `[AddCommMonoid X] [Preorder X]` | `a ≤ b → a + c ≤ b + c` |
| `IsOrderedCancelAddMonoid` | the same | and `a + b ≤ a + c → b ≤ c` |
| `IsStrictOrderedRing` | `[CommSemiring X] [PartialOrder X]` | and `0 ≤ 1`, `0 ≠ 1`, `0 < a → b < c → a * b < a * c` |

Each class is a `Prop`. It holds no operation: `+`, `*`, `≤` and `<` are
those of the structure and the order it is given.

A class asks for the weakest structure and order that can state its law. A
lemma asks for what its proof needs, which is usually more: a linear order
in place of a preorder, a group in place of a monoid.

Where the laws come from:

* `IsOrderedAddMonoid` is certified by each number system.
* `IsOrderedCancelAddMonoid` is free where there is cancellation and a
  linear order. `Aim/Algebra/Theorems/Ordered.lean` proves it.
* `IsStrictOrderedRing` is certified by each number system. In a ring its
  last law follows from "a product of positive elements is positive",
  through `c - b`. The natural numbers have no `c - b` and prove it
  directly.
* The other way, "a product of positive elements is positive" follows from
  the last law with `b = 0`. `Aim/Algebra/Theorems/Ordered.lean` states it
  and declares the instance of `IsMulPos`; the proof is an open exercise.
* `Aim/Algebra/Theorems/OrderedRing.lean` derives `0 ≤ 1` and the last law
  from positive products in a commutative ring, and declares the instance
  of `IsStrictOrderedRing`. A construction that proves the two order laws
  of a textbook is certified through it.

An ordered field is `Field`, `LinearOrder` and `IsStrictOrderedRing` in one
class, `OrderedField` in `Aim/Algebra/Structures/Field.lean`.

Differences from Mathlib:

* Mathlib's `IsOrderedAddMonoid` has a second law, `add_le_add_right`
  (`a ≤ b → c + a ≤ c + b`), with a default proof from commutativity. Here
  it is a lemma.
* Mathlib's `IsStrictOrderedRing` is stated over a semiring that need not
  be commutative, so it has `mul_lt_mul_of_pos_right` as well. Here the
  semiring is commutative and the right side is a lemma. Mathlib says
  `Nontrivial`; here it is `0 ≠ 1`, the class `IsZeroNeOne`.

The same compatibility on bare `+`, `*`, `≤` and `<`, which a contract can
state before any structure is certified, is in
`Aim/Algebra/Laws/Ordered.lean`.
-/

namespace Aim

universe u

/-- An ordered commutative monoid under `+`: adding the same element on the
right preserves `≤`.

  ∀ a b : X,  a ≤ b → ∀ c : X,  a + c ≤ b + c -/
class IsOrderedAddMonoid (X : Type u) [AddCommMonoid X] [Preorder X] :
    Prop where
  add_le_add_left : ∀ a b : X, a ≤ b → ∀ c : X, a + c ≤ b + c

/-- An ordered commutative monoid under `+` in which a summand can be
cancelled from `≤`.

  ∀ a b c : X,  a + b ≤ a + c → b ≤ c -/
class IsOrderedCancelAddMonoid (X : Type u) [AddCommMonoid X] [Preorder X] :
    Prop
    extends IsOrderedAddMonoid X where
  le_of_add_le_add_left : ∀ a b c : X, a + b ≤ a + c → b ≤ c

/-- A strictly ordered commutative semiring: an ordered monoid under `+`
with cancellation, in which `0 ≤ 1`, `0 ≠ 1`, and multiplication by a
positive element preserves `<`.

  ∀ a : X,  0 < a → ∀ b c : X,  b < c → a * b < a * c -/
class IsStrictOrderedRing (X : Type u) [CommSemiring X] [PartialOrder X] :
    Prop
    extends IsOrderedCancelAddMonoid X, IsZeroNeOne X where
  zero_le_one : (0 : X) ≤ 1
  mul_lt_mul_of_pos_left : ∀ a : X, 0 < a → ∀ b c : X, b < c → a * b < a * c

end Aim
