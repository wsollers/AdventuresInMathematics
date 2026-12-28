/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.Group
import Aim.OrderTheory.Orders.LinearOrder

/-!
# Laws of ordered structures that follow from other laws

One law of `Aim/Algebra/Structures/Ordered.lean` is proved here from the
others, and the instance follows it, so no number system has to prove it.

| Law | From | Instance |
|---|---|---|
| `a + b ≤ a + c → b ≤ c` | cancellation for `+`, a linear order, and `a ≤ b → a + c ≤ b + c` | `IsOrderedCancelAddMonoid` |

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

end Aim
