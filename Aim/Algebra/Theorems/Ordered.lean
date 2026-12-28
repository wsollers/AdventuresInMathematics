/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.Group
import Aim.OrderTheory.Orders.LinearOrder

/-!
# Laws of ordered structures that follow from other laws

Each law here is derived from others, and the instance follows it, so no
number system has to prove it.

| Law | From | Instance |
|---|---|---|
| `a + b ≤ a + c → b ≤ c` | cancellation for `+`, a linear order, and `a ≤ b → a + c ≤ b + c` | `IsOrderedCancelAddMonoid` |
| `0 < a → 0 < b → 0 < a * b` | `0 < a → b < c → a * b < a * c`, with `b = 0` | `IsMulPos` |

The last instance of the file is not a derivation: the law class
`IsAddLEAddLeft` and the mixin `IsOrderedAddMonoid` state the same law, and
the instance passes it from one to the other.

The derivations the other way, from positive products to the two laws of a
strictly ordered ring, are in `Aim/Algebra/Theorems/OrderedRing.lean`.

The second row is `mul_pos_of_mul_lt_mul_of_pos_left`. It is an open
exercise, added 27 December 2026. The lemmas of multiplication and order in
`Aim/Algebra/Arithmetic/Multiplication/` cite `IsMulPos.mul_pos`, so in a
strictly ordered ring every one of them rests on this proof.

So a structure with

    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]

is an `IsOrderedCancelAddMonoid`. The natural numbers are one, and so is
every ordered abelian group, because a group has cancellation
(`Aim/Algebra/Theorems/Group.lean`).

The derivation is named for what it is derived from, as in
`Aim/Algebra/Arithmetic/Subtraction/Basic.lean`. The short name
`le_of_add_le_add_left` is the lemma of an ordered field today.
-/

namespace Aim

universe u

/-- In a commutative monoid with cancellation and a linear order that `+`
respects, a summand on the left can be cancelled from `≤`. This derives
the law of `IsOrderedCancelAddMonoid`.

  ∀ a b c : X,  a + b ≤ a + c → b ≤ c -/
theorem le_of_add_le_add_left_of_cancel {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]
    (a b c : X) (h : a + b ≤ a + c) : b ≤ c := by
  -- The order is total: `b ≤ c`, or `c ≤ b`.
  rcases le_total b c with hbc | hcb
  · exact hbc
  · -- From `c ≤ b`, adding `a`: `a + c ≤ a + b`.
    have h1 : c + a ≤ b + a := IsOrderedAddMonoid.add_le_add_left c b hcb a
    rw [add_comm c a, add_comm b a] at h1
    -- With the hypothesis, `a + b = a + c`.
    have heq : a + b = a + c := le_antisymm h h1
    -- Cancel `a`.
    have hbc : b = c := add_left_cancel a b c heq
    rw [hbc]
    exact le_refl c

/-- A commutative monoid with cancellation, a linear order and
`a ≤ b → a + c ≤ b + c` has `a + b ≤ a + c → b ≤ c`.
`le_of_add_le_add_left_of_cancel` is the proof. -/
instance {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] :
    IsOrderedCancelAddMonoid X :=
  { le_of_add_le_add_left := le_of_add_le_add_left_of_cancel }

/-- In a strictly ordered commutative semiring, a product of positive
elements is positive. This derives the law of `IsMulPos` from the law of
`IsStrictOrderedRing`; to use the law, cite `IsMulPos.mul_pos`.

  ∀ a b : R,  0 < a → 0 < b → 0 < a * b -/
theorem mul_pos_of_mul_lt_mul_of_pos_left {R : Type u}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (a b : R) (a_pos : 0 < a) (b_pos : 0 < b) : 0 < a * b := by
  sorry

/-- A strictly ordered commutative semiring has positive products.
`mul_pos_of_mul_lt_mul_of_pos_left` is the proof. -/
instance {R : Type u} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    IsMulPos R :=
  ⟨mul_pos_of_mul_lt_mul_of_pos_left⟩

/-- A commutative monoid with a preorder and the law
`a ≤ b → a + c ≤ b + c` is an ordered monoid under `+`: the law class and
the mixin state the same law. -/
instance {X : Type u} [AddCommMonoid X] [Preorder X] [IsAddLEAddLeft X] :
    IsOrderedAddMonoid X :=
  ⟨IsAddLEAddLeft.add_le_add_left⟩

end Aim
