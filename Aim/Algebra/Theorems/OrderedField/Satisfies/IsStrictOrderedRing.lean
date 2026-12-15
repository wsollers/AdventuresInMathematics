/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.OrderedField.Satisfies.IsOrderedAddMonoid
import Aim.Algebra.Theorems.OrderedField.Multiplication.Signs

/-!
# An ordered field is a strictly ordered ring

A certificate: an ordered field has what a lemma of ordered multiplication
asks for.

    [CommRing X] [LinearOrder X] [IsStrictOrderedRing X]

| Law | Where it comes from |
|---|---|
| `IsOrderedCancelAddMonoid` | `Satisfies/IsOrderedAddMonoid.lean` and `Aim/Algebra/Theorems/Ordered.lean` |
| `0 ≠ 1` | an axiom of `Field` |
| `0 ≤ 1` | `zero_le_one`, in `Multiplication/Signs.lean` |
| `0 < a → b < c → a * b < a * c` | `mul_lt_mul_of_pos_left`, in `Multiplication/Multiplication.lean` |

`OrderedField` is given one law that joins `*` to the order: a product of
positive elements is positive. The last two rows are proved from it, and
this certificate cites those proofs. It is as proved as they are.
-/

namespace Aim

universe u

/-- An ordered field is a strictly ordered commutative ring. -/
instance OrderedField.instIsStrictOrderedRing {F : Type u} [OrderedField F] :
    IsStrictOrderedRing F :=
  { zero_le_one := zero_le_one
    mul_lt_mul_of_pos_left := fun _ ha _ _ hbc => mul_lt_mul_of_pos_left hbc ha }

end Aim
