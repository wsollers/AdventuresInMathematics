import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue

/-! # Absolute value with known signs and bounds -/

namespace Aim

universe u

theorem abs_of_nonpos {F : Type u} [OrderedField F] {x : F} (hx : x ≤ 0) :
    abs x = -x := by
  apply abs_eq_neg_of_le_neg
  calc
    x ≤ 0 := hx
    _ ≤ -x := by aim_sub_order

/-- Taking the absolute value twice is taking it once. The name is Mathlib's.

  ∀ x : F,  abs (abs x) = abs x -/
theorem abs_abs {F : Type u} [OrderedField F] (x : F) : abs (abs x) = abs x :=
  abs_of_nonneg (abs_nonneg x)

attribute [aim_abs_rule] abs_zero abs_neg abs_abs abs_of_nonneg abs_of_nonpos
  abs_eq_zero abs_nonneg le_abs_self neg_le_abs abs_add_le
attribute [aim_order_step] abs_le_of_le_of_neg_le

end Aim
