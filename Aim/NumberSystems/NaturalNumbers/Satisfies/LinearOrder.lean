import Aim.OrderTheory.Orders.LinearOrder
import Aim.NumberSystems.NaturalNumbers.Satisfies.TotalOrder

/-!
# The natural numbers are a linear order

This is a certificate that the contract satisfies an order structure. It
is stated once, for any system of natural numbers, so every construction
has it through its own certificate that it satisfies the contract.

No field is written here. `LinearOrder` is a total order in which `a ≤ b`
can be decided, and each part is already an instance:

| Part | Where it comes from |
|---|---|
| `TotalOrder` | `Satisfies/TotalOrder.lean` |
| `LEDecidable` | the contract carries the decision of `a ≤ b` |

`LinearOrder` is the order that a lemma of ordered algebra asks for. The
name is Mathlib's.

This certificate is as proved as the theorems it cites. While a theorem in
`Theorems/Ordering.lean` is an open exercise, so is this.
-/

namespace Aim

universe u

/-- Any system of natural numbers is linearly ordered by `≤`. -/
instance {N : Type u} [NaturalNumbers N] : LinearOrder N :=
  { }

end Aim
