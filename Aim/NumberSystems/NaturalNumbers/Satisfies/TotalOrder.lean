import Aim.OrderTheory.Orders.TotalOrder
import Aim.NumberSystems.NaturalNumbers.Theorems.Ordering

/-!
# The natural numbers are a total order

This is a certificate that the contract satisfies an order structure. It
is stated once, for any system of natural numbers, so every construction
has it through its own certificate that it satisfies the contract.

No field is written here. `TotalOrder` is a bundle of five laws, and each
is already an instance:

| Law | Where it comes from |
|---|---|
| `IsLERefl` | `NaturalNumbers.le_refl` |
| `IsLETrans` | `NaturalNumbers.le_trans` |
| `IsLTIffLENotLE` | the contract's statement `a < b ↔ a ≤ b ∧ ¬b ≤ a` |
| `IsLEAntisymm` | `NaturalNumbers.le_antisymm` |
| `IsLETotal` | `NaturalNumbers.le_total` |

The `≤` and the `<` of the bundle are the contract's own. The bundles
under this one (`PartialOrder`, `Preorder`) follow from it, because each
bundle extends the one below.

The decision of `a ≤ b` is not part of `TotalOrder`. The contract carries
it separately, as `LEDecidable`, and with it `max` and `min` of
`Aim/OrderTheory/MinMax.lean` are defined on the natural numbers.

This certificate is as proved as the theorems it cites. While a theorem in
`Theorems/Ordering.lean` is an open exercise, so is this.
-/

namespace Aim

universe u

/-- Any system of natural numbers is totally ordered by `≤`. -/
instance {N : Type u} [NaturalNumbers N] : TotalOrder N :=
  { }

end Aim
