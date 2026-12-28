/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Group
import Aim.OrderTheory.Orders.LinearOrder
import Aim.OrderTheory.MinMax

/-!
# Absolute value

`abs x` is the larger of `x` and `-x`. It is defined once, for a group
written `+` that has a linear order: the group gives `-x`, and the linear
order gives `max`, because `a ≤ b` is decided.

The definition asks for no law that joins the order to `+`. The lemmas do,
and are in `Basic.lean`.

Until 27 December 2026 `abs` was defined for an ordered field, in
`Aim/Algebra/Structures/Field.lean`. That file imports this one, so every
file that has an ordered field can still write `abs x`.

Mathlib defines `|a|` as `a ⊔ -a` for a group with a lattice order.
-/

namespace Aim

universe u

/-- Absolute value: `|x| = max x (-x)`. -/
def abs {X : Type u} [AddGroup X] [LinearOrder X] (x : X) : X :=
  max x (-x)

end Aim
