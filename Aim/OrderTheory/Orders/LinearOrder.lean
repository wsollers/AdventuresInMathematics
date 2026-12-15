/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.TotalOrder

/-!
# Linear orders

A linear order is a total order in which `a ≤ b` can be decided. The name
is Mathlib's, and it is the order that a lemma of ordered algebra asks for:

    [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]

`TotalOrder` is the mathematical contract: the five laws of `≤` and `<`.
`LEDecidable` is the computational one, and `max` and `min` of
`Aim/OrderTheory/MinMax.lean` branch on it. `LinearOrder` is the two
together and adds nothing. A statement of order theory that decides nothing
keeps `[TotalOrder X]`.

Mathlib's `LinearOrder` also carries `max`, `min`, `compare` and the
decision of `=` and `<`. Here `max` and `min` are defined from the two
parents, and the rest is not written.
-/

namespace Aim

universe u

/-- A linear order: a total order in which `a ≤ b` can be decided. -/
class LinearOrder (X : Type u)
    extends TotalOrder X, LEDecidable X

end Aim
