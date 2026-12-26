/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.AbsorbingElement
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Operations.Interface.InducedLaw
import Aim.Algebra.Laws.Operation

/-!
# Theorems about cancellable elements

Bourbaki, *Algebra I*, I, §2, no. 2, Definition 5 and Proposition 2, p. 15.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `a` is left cancellable exactly when left translation by `a` is an
injective mapping. -/
theorem isLeftCancellable_iff_injective {X : Type u} [SetModel X] [SetModel (X × X)]
    {op : BinaryOperation X} {a : X} :
    op.IsLeftCancellable a ↔ (Mapping.ofLean (op.leftTranslation a)).Injective := by
    sorry

/-- `a` is right cancellable exactly when right translation by `a` is an
injective mapping. -/
theorem isRightCancellable_iff_injective {X : Type u} [SetModel X] [SetModel (X × X)]
    {op : BinaryOperation X} {a : X} :
    op.IsRightCancellable a ↔ (Mapping.ofLean (op.rightTranslation a)).Injective := by
    sorry

/-- An identity element is cancellable. -/
theorem IsIdentity.isCancellable {X : Type u} {op : BinaryOperation X} {e : X}
    (e_identity : op.IsIdentity e) : op.IsCancellable e := by
    sorry

/-- An element that is left absorbing and left cancellable leaves room for
only one element. -/
theorem IsLeftAbsorbing.eq_of_isLeftCancellable {X : Type u} {op : BinaryOperation X} {z : X}
    (z_absorbing : op.IsLeftAbsorbing z) (z_cancellable : op.IsLeftCancellable z)
    (x y : X) : x = y := by
    sorry

/-- The left cancellable elements of an associative law form a stable subset
(Proposition 2). -/
theorem Associative.isStable_leftCancellable {X : Type u} [SetModel X]
    {op : BinaryOperation X} (op_associative : op.Associative) :
    op.IsStable {a | op.IsLeftCancellable a} := by
    sorry

/-- The right cancellable elements of an associative law form a stable
subset (Proposition 2). -/
theorem Associative.isStable_rightCancellable {X : Type u} [SetModel X]
    {op : BinaryOperation X} (op_associative : op.Associative) :
    op.IsStable {a | op.IsRightCancellable a} := by
    sorry

/-- The cancellable elements of an associative law form a stable subset
(Proposition 2). -/
theorem Associative.isStable_cancellable {X : Type u} [SetModel X]
    {op : BinaryOperation X} (op_associative : op.Associative) :
    op.IsStable {a | op.IsCancellable a} := by
    sorry

end BinaryOperation

/-- The class `IsCancellable X` says that every element of `X` is cancellable
under addition. -/
theorem isCancellable_iff {X : Type u} [Add X] :
    IsCancellable X ↔ ∀ a : X, (addition X).IsCancellable a := by
    sorry

end Aim
