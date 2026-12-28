/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.IdempotentElement
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Operations.Interface.InducedLaw
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about idempotent elements

Bourbaki, *Algebra I*, I, §1, no. 4, Example 2, p. 7, for the stable subset
`{a}`. The others follow from the definitions.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `a` is idempotent exactly when the subset `{a}` is stable (p. 7). -/
theorem isIdempotent_iff_isStable_singleton {X : Type u} [SetModel X] {op : BinaryOperation X}
    {a : X} : op.IsIdempotent a ↔ op.IsStable {a} := by
    sorry

/-- A left identity is idempotent. -/
theorem IsLeftIdentity.isIdempotent {X : Type u} {op : BinaryOperation X} {e : X}
    (e_identity : op.IsLeftIdentity e) : op.IsIdempotent e := by
    sorry

/-- A left absorbing element is idempotent. -/
theorem IsLeftAbsorbing.isIdempotent {X : Type u} {op : BinaryOperation X} {z : X}
    (z_absorbing : op.IsLeftAbsorbing z) : op.IsIdempotent z := by
    sorry

/-- The identity is the only idempotent element that is left cancellable. -/
theorem IsIdempotent.eq_identity_of_isLeftCancellable {X : Type u} {op : BinaryOperation X}
    {e a : X} (e_identity : op.IsRightIdentity e) (a_idempotent : op.IsIdempotent a)
    (a_cancellable : op.IsLeftCancellable a) : a = e := by
    sorry

end BinaryOperation

end Aim
