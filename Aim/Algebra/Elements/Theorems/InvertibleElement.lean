/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.InvertibleElement
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Operations.Interface.InducedLaw
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about invertible elements

Bourbaki, *Algebra I*, I, §2, no. 3, pp. 16–17: Example 1, Proposition 3 and
its remark, Propositions 4 and 5. A theorem that needs a monoid assumes that
the law is associative and that `e` is its identity.
-/

namespace Aim

universe u

namespace BinaryOperation

-- ## Inverses

/-- An identity element is its own inverse (Example 1). -/
theorem IsIdentity.isInverse_self {X : Type u} {op : BinaryOperation X} {e : X}
    (e_identity : op.IsIdentity e) : op.IsInverse e e e := by
    sorry

/-- If `b` is an inverse of `a`, then `a` is an inverse of `b`. -/
theorem IsInverse.symm {X : Type u} {op : BinaryOperation X} {e a b : X}
    (b_inverse : op.IsInverse e b a) : op.IsInverse e a b := by
    sorry

/-- For a commutative law a left inverse is an inverse. -/
theorem IsLeftInverse.isInverse_of_commutative {X : Type u} {op : BinaryOperation X}
    {e a b : X} (b_inverse : op.IsLeftInverse e b a) (op_commutative : op.Commutative) :
    op.IsInverse e b a := by
    sorry

/-- In a monoid a left inverse and a right inverse of one element are equal
(Proposition 3). -/
theorem IsLeftInverse.eq_of_isRightInverse {X : Type u} {op : BinaryOperation X}
    {e a b c : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (b_inverse : op.IsLeftInverse e b a) (c_inverse : op.IsRightInverse e c a) : b = c := by
    sorry

/-- In a monoid an element has at most one inverse (Proposition 3). -/
theorem IsInverse.unique {X : Type u} {op : BinaryOperation X} {e a b c : X}
    (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (b_inverse : op.IsInverse e b a) (c_inverse : op.IsInverse e c a) : b = c := by
    sorry

-- ## Invertible elements and translations

/-- In a monoid `a` is left invertible exactly when right translation by `a`
is surjective (Proposition 3). -/
theorem isLeftInvertible_iff_rightTranslation_surjective {X : Type u}
    {op : BinaryOperation X} {e a : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsLeftInvertible e a ↔ ∀ y, ∃ x, op.rightTranslation a x = y := by
    sorry

/-- In a monoid `a` is right invertible exactly when left translation by `a`
is surjective (Proposition 3). -/
theorem isRightInvertible_iff_leftTranslation_surjective {X : Type u}
    {op : BinaryOperation X} {e a : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsRightInvertible e a ↔ ∀ y, ∃ x, op.leftTranslation a x = y := by
    sorry

/-- In a monoid an element is invertible exactly when it is left invertible
and right invertible (Proposition 3). -/
theorem isInvertible_iff_left_and_right {X : Type u} {op : BinaryOperation X} {e a : X}
    (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsInvertible e a ↔ op.IsLeftInvertible e a ∧ op.IsRightInvertible e a := by
    sorry

/-- In a monoid a left invertible element is left cancellable (Remark). -/
theorem IsLeftInvertible.isLeftCancellable {X : Type u} {op : BinaryOperation X} {e a : X}
    (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (a_invertible : op.IsLeftInvertible e a) : op.IsLeftCancellable a := by
    sorry

/-- In a monoid a right invertible element is right cancellable. -/
theorem IsRightInvertible.isRightCancellable {X : Type u} {op : BinaryOperation X}
    {e a : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (a_invertible : op.IsRightInvertible e a) : op.IsRightCancellable a := by
    sorry

/-- In a monoid `a` is invertible exactly when left translation by `a` is
bijective (Remark). -/
theorem isInvertible_iff_leftTranslation_bijective {X : Type u} {op : BinaryOperation X}
    {e a : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsInvertible e a ↔
        op.IsLeftCancellable a ∧ ∀ y, ∃ x, op.leftTranslation a x = y := by
    sorry

/-- In a monoid `a` is invertible exactly when right translation by `a` is
bijective (Remark). -/
theorem isInvertible_iff_rightTranslation_bijective {X : Type u} {op : BinaryOperation X}
    {e a : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsInvertible e a ↔
        op.IsRightCancellable a ∧ ∀ y, ∃ x, op.rightTranslation a x = y := by
    sorry

-- ## Inverses of composites

/-- In a monoid the inverse of `op a b` composes the inverses in the other
order (Proposition 4). -/
theorem IsInverse.op {X : Type u} {op : BinaryOperation X} {e a b c d : X}
    (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (c_inverse : op.IsInverse e c a) (d_inverse : op.IsInverse e d b) :
    op.IsInverse e (op d c) (op a b) := by
    sorry

/-- The invertible elements of a monoid form a stable subset (Proposition 4,
Corollary 2). -/
theorem Associative.isStable_invertible {X : Type u} [SetModel X] {op : BinaryOperation X}
    {e : X} (op_associative : op.Associative) (e_identity : op.IsIdentity e) :
    op.IsStable {a | op.IsInvertible e a} := by
    sorry

/-- In a monoid, if `a` commutes with `x`, then so does its inverse
(Proposition 5). -/
theorem IsInverse.commutes {X : Type u} {op : BinaryOperation X} {e a b x : X}
    (op_associative : op.Associative) (e_identity : op.IsIdentity e)
    (b_inverse : op.IsInverse e b a) (a_commutes : op a x = op x a) : op b x = op x b := by
    sorry

end BinaryOperation

end Aim
