import Aim.Algebra.Operations.Interface.Properties

/-! # Theorems about the properties of a binary operation -/

namespace Aim.BinaryOperation

universe u

/-- Swapping the inputs of a commutative operation preserves an equation
with a specified result. -/
theorem Commutative.apply_eq_iff_swap {X : Type u} {op : BinaryOperation X}
    (op_commutative : op.Commutative) (a b c : X) :
    op a b = c ↔ op b a = c := by
    sorry

end Aim.BinaryOperation
