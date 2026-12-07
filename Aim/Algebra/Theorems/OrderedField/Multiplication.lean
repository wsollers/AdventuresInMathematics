/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Subtraction

/-!
# Multiplication and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

-- ## Order with multiplication

/-- The product of two nonnegative elements is nonnegative. -/
lemma mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  sorry

/-- Multiplication by a positive right factor preserves `<`. -/
proposition mul_lt_mul_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  sorry

/-- Multiplication by a positive left factor preserves `<`. -/
proposition mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  sorry

/-- Multiplication by a nonnegative right factor preserves `≤`. -/
proposition mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  sorry

/-- Multiplication by a nonnegative left factor preserves `≤`. -/
proposition mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  sorry

/-- Multiplication by a negative right factor reverses `<`. -/
proposition mul_lt_mul_of_neg_right {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : c < 0) : b * c < a * c := by
  sorry

/-- Multiplication by a negative left factor reverses `<`. -/
proposition mul_lt_mul_of_neg_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : c < 0) : c * b < c * a := by
  sorry

/-- Multiplication by a nonpositive right factor reverses `≤`. -/
proposition mul_le_mul_of_nonpos_right {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  sorry

/-- Multiplication by a nonpositive left factor reverses `≤`. -/
proposition mul_le_mul_of_nonpos_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  sorry

end Aim
