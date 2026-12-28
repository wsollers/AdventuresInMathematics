/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Group
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic

/-!
# An abelian group has cancellation

A certificate from one structure to the one below it. No law is written
here. `AddCancelCommMonoid` is a commutative monoid with cancellation on the
left and on the right, and an abelian group has each:

| Law | Where it comes from |
|---|---|
| the commutative monoid | `AddCommGroup` extends `AddCommMonoid` |
| `IsAddLeftCancel` | `add_left_cancel_of_add_neg`, in `Arithmetic/Subtraction/Basic.lean` |
| `IsAddRightCancel` | `add_right_cancel_of_add_neg`, in `Arithmetic/Subtraction/Basic.lean` |

So a lemma stated for `[AddCancelCommMonoid X]`, which the natural numbers
can use, applies to every abelian group, and so to a ring and a field.

`a - b` is defined for a group in `Aim/Algebra/Structures/Group.lean`.
-/

namespace Aim

universe u

/-- An abelian group is a commutative monoid with cancellation. -/
instance {X : Type u} [AddCommGroup X] : AddCancelCommMonoid X :=
  { }

end Aim
