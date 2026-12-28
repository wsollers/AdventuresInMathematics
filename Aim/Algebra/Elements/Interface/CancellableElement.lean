/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.Translation

/-!
# Cancellable elements

Bourbaki, *Algebra I*, I, §2, no. 2, Definition 5, p. 15: an element is left
cancellable when left translation by it is injective, right cancellable when
right translation by it is injective, and cancellable when it is both.
Bourbaki's other word for cancellable is regular.

This is a property of one element. That every element is cancellable is a
law of the operation: `op.Cancellative`, in
`Aim/Algebra/Operations/Interface/Properties.lean`.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `a` is left cancellable: left translation by `a` is injective. -/
def IsLeftCancellable {X : Type u} (op : BinaryOperation X) (a : X) : Prop :=
    ∀ x y : X, op.leftTranslation a x = op.leftTranslation a y → x = y

/-- `a` is right cancellable: right translation by `a` is injective. -/
def IsRightCancellable {X : Type u} (op : BinaryOperation X) (a : X) : Prop :=
    ∀ x y : X, op.rightTranslation a x = op.rightTranslation a y → x = y

/-- `a` is cancellable: left cancellable and right cancellable. -/
def IsCancellable {X : Type u} (op : BinaryOperation X) (a : X) : Prop :=
    op.IsLeftCancellable a ∧ op.IsRightCancellable a

end BinaryOperation

end Aim
