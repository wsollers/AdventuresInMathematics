import Aim.Algebra.Theorems.OrderedField.Multiplication.Rules

/-! # Clearing denominators in equations and inequalities -/

namespace Aim

universe u

attribute [aim_product] IsDivEqMulInv.div_eq_mul_inv
attribute [aim_fraction] mul_div_cancel_right mul_div_cancel_left div_mul_cancel_right
  div_mul_cancel_left IsMulInvCancel.mul_inv_cancel inv_mul_cancel

private theorem div_mul_swap {F : Type u} [Field F] (a b c : F) :
    a / b * c = (a * c) / b := by
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem clear_div_eq_left_nonzero {F : Type u} [Field F] {a b c : F} (hb : b ≠ 0) :
    a / b = c ↔ a = c * b := by
  calc
    _ ↔ a / b * b = c * b := (mul_eq_mul_right_iff hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b hb]

private theorem clear_div_eq_right_nonzero {F : Type u} [Field F] {a b c : F} (hb : b ≠ 0) :
    c = a / b ↔ c * b = a := by
  calc
    _ ↔ c * b = a / b * b := (mul_eq_mul_right_iff hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b hb]

private theorem clear_div_lt_left_pos {F : Type u} [OrderedField F] {a b c : F} (hb : 0 < b) :
    a / b < c ↔ a < c * b := by
  calc
    _ ↔ a / b * b < c * b := (mul_lt_mul_iff_of_pos_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (Ne.symm (ne_of_lt hb))]

private theorem clear_div_lt_left_neg {F : Type u} [OrderedField F] {a b c : F} (hb : b < 0) :
    a / b < c ↔ c * b < a := by
  calc
    _ ↔ c * b < a / b * b := (mul_lt_mul_iff_of_neg_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (ne_of_lt hb)]

private theorem clear_div_lt_right_pos {F : Type u} [OrderedField F] {a b c : F} (hb : 0 < b) :
    c < a / b ↔ c * b < a := by
  calc
    _ ↔ c * b < a / b * b := (mul_lt_mul_iff_of_pos_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (Ne.symm (ne_of_lt hb))]

private theorem clear_div_lt_right_neg {F : Type u} [OrderedField F] {a b c : F} (hb : b < 0) :
    c < a / b ↔ a < c * b := by
  calc
    _ ↔ a / b * b < c * b := (mul_lt_mul_iff_of_neg_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (ne_of_lt hb)]

private theorem clear_div_le_left_pos {F : Type u} [OrderedField F] {a b c : F} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  calc
    _ ↔ a / b * b ≤ c * b := (mul_le_mul_iff_of_pos_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (Ne.symm (ne_of_lt hb))]

private theorem clear_div_le_left_neg {F : Type u} [OrderedField F] {a b c : F} (hb : b < 0) :
    a / b ≤ c ↔ c * b ≤ a := by
  calc
    _ ↔ c * b ≤ a / b * b := (mul_le_mul_iff_of_neg_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (ne_of_lt hb)]

private theorem clear_div_le_right_pos {F : Type u} [OrderedField F] {a b c : F} (hb : 0 < b) :
    c ≤ a / b ↔ c * b ≤ a := by
  calc
    _ ↔ c * b ≤ a / b * b := (mul_le_mul_iff_of_pos_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (Ne.symm (ne_of_lt hb))]

private theorem clear_div_le_right_neg {F : Type u} [OrderedField F] {a b c : F} (hb : b < 0) :
    c ≤ a / b ↔ a ≤ c * b := by
  calc
    _ ↔ a / b * b ≤ c * b := (mul_le_mul_iff_of_neg_right hb).symm
    _ ↔ _ := by rw [div_mul_cancel_right a b (ne_of_lt hb)]

attribute [aim_cross] div_mul_swap
  clear_div_eq_left_nonzero clear_div_eq_right_nonzero
  clear_div_lt_left_pos clear_div_lt_left_neg
  clear_div_lt_right_pos clear_div_lt_right_neg
  clear_div_le_left_pos clear_div_le_left_neg
  clear_div_le_right_pos clear_div_le_right_neg

theorem div_same_eq_iff {F : Type u} [Field F] {a b c : F} (hc : c ≠ 0) :
    a / c = b / c ↔ a = b := by
  rw [clear_div_eq_left_nonzero hc, div_mul_cancel_right b c hc]

theorem div_same_lt_iff_pos {F : Type u} [OrderedField F] {a b c : F} (hc : 0 < c) :
    a / c < b / c ↔ a < b := by
  rw [clear_div_lt_left_pos hc, div_mul_cancel_right b c (Ne.symm (ne_of_lt hc))]

theorem div_same_lt_iff_neg {F : Type u} [OrderedField F] {a b c : F} (hc : c < 0) :
    a / c < b / c ↔ b < a := by
  rw [clear_div_lt_left_neg hc, div_mul_cancel_right b c (ne_of_lt hc)]

theorem div_same_le_iff_pos {F : Type u} [OrderedField F] {a b c : F} (hc : 0 < c) :
    a / c ≤ b / c ↔ a ≤ b := by
  rw [clear_div_le_left_pos hc, div_mul_cancel_right b c (Ne.symm (ne_of_lt hc))]

theorem div_same_le_iff_neg {F : Type u} [OrderedField F] {a b c : F} (hc : c < 0) :
    a / c ≤ b / c ↔ b ≤ a := by
  rw [clear_div_le_left_neg hc, div_mul_cancel_right b c (ne_of_lt hc)]

end Aim
