import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.Ordered
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid
import Aim.NumberSystems.NaturalNumbers.Satisfies.LinearOrder

/-!
# The natural numbers are an ordered monoid under `+`

This is a certificate that the contract satisfies an ordered structure. It
is stated once, for any system of natural numbers, so every construction
has it through its own certificate that it satisfies the contract.

With it the natural numbers have what a lemma of ordered addition asks
for:

    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]

| Part | Where it comes from |
|---|---|
| `AddCancelCommMonoid` | `Satisfies/AddCancelCommMonoid.lean` |
| `LinearOrder` | `Satisfies/LinearOrder.lean` |
| `IsOrderedAddMonoid` | here, from `NaturalNumbers.add_le_add_left` (Landau, Theorem 19) |
| `IsOrderedCancelAddMonoid` | free, by `Aim/Algebra/Theorems/Ordered.lean`, from cancellation |

The natural numbers are not yet an `IsStrictOrderedRing`. Three laws are
missing: `0 ≤ 1`, `0 ≠ 1` and `0 < a → b < c → a * b < a * c`.

This certificate is as proved as the theorems it cites. While a theorem in
`Theorems/Addition.lean` or `Theorems/Ordering.lean` is an open exercise,
so is this.
-/

namespace Aim

universe u

/-- In any system of natural numbers, adding the same number on the right
preserves `≤`. -/
instance NaturalNumbers.instIsOrderedAddMonoid {N : Type u} [NaturalNumbers N] :
    IsOrderedAddMonoid N :=
  ⟨IsAddLEAddLeft.add_le_add_left⟩

end Aim
