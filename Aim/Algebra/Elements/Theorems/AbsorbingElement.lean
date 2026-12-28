/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.AbsorbingElement
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about absorbing elements

A law has at most one absorbing element. Every proof in this file is written.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- A left absorbing element and a right absorbing element of one operation
are equal.

`op z w` is `z` because `z` is left absorbing, and it is `w` because `w` is
right absorbing. -/
theorem IsLeftAbsorbing.eq_of_isRightAbsorbing {X : Type u}
    {op : BinaryOperation X} {z w : X}
    (hz : op.IsLeftAbsorbing z) (hw : op.IsRightAbsorbing w) : z = w := by
    have hleft : op z w = z := hz w
    have hright : op z w = w := hw z
    rw [hleft] at hright
    exact hright

/-- An operation has at most one absorbing element. -/
theorem IsAbsorbing.unique {X : Type u} {op : BinaryOperation X} {z w : X}
    (hz : op.IsAbsorbing z) (hw : op.IsAbsorbing w) : z = w := by
    exact IsLeftAbsorbing.eq_of_isRightAbsorbing hz.1 hw.2

end BinaryOperation

end Aim
