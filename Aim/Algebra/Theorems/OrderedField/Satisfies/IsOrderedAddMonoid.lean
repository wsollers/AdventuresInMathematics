/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Theorems.Ordered

/-!
# An ordered field is an ordered monoid under `+`

A certificate: an ordered field has what a lemma of ordered addition asks
for.

    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]
    [AddCommGroup X]        [LinearOrder X] [IsOrderedAddMonoid X]

| Part | Where it comes from |
|---|---|
| `AddCommGroup` | `Field` extends `CommRing`, `Aim/Algebra/Structures/Field.lean` |
| `AddCancelCommMonoid` | an abelian group has cancellation, `Aim/Algebra/Theorems/Group.lean` |
| `LinearOrder` | `OrderedField` extends it, `Aim/Algebra/Structures/Field.lean` |
| `IsOrderedAddMonoid` | here, from the axiom `IsAddLEAddLeft` of `OrderedField` |
| `IsOrderedCancelAddMonoid` | free, by `Aim/Algebra/Theorems/Ordered.lean` |

The one law cited is an axiom of `OrderedField`, so this certificate has
no open exercise under it.
-/

namespace Aim

universe u

/-- In an ordered field, adding the same element on the right preserves
`≤`. The law is the axiom of `OrderedField`. -/
instance OrderedField.instIsOrderedAddMonoid {F : Type u} [OrderedField F] :
    IsOrderedAddMonoid F :=
  ⟨IsAddLEAddLeft.add_le_add_left⟩

end Aim
