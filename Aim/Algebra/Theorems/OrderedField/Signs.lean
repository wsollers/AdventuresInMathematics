/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Multiplication

/-!
# Signs and squares

The sign of a product, squares, and the sign of `1`.

Ordered-field results, in namespace `Aim`. Throughout, `F` is an ordered
field and `a`, `b` are elements of `F`.
-/

namespace Aim

universe u

-- ## The sign of a product
--
-- The axiom `mul_pos` is the case of two positive factors. These are the
-- other three cases.

/-- The product of two negative elements is positive.

  ∀ a b : F,  a < 0 → b < 0 → 0 < a * b -/
lemma mul_pos_of_neg_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  sorry

/-- A positive element times a negative one is negative.

  ∀ a b : F,  0 < a → b < 0 → a * b < 0 -/
lemma mul_neg_of_pos_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  sorry

/-- A negative element times a positive one is negative.

  ∀ a b : F,  a < 0 → 0 < b → a * b < 0 -/
lemma mul_neg_of_neg_of_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  sorry

-- ## Squares and one
--
-- The squares come first: `1` is the square `1 * 1`, so `zero_lt_one` can
-- use `mul_self_pos`.

/-- The square of a nonzero element is strictly positive. -/
lemma mul_self_pos {F : Type u} [OrderedField F] {a : F}
    (ha : a ≠ 0) : 0 < a * a := by
  sorry

/-- The square of any element is nonnegative. -/
lemma mul_self_nonneg {F : Type u} [OrderedField F] (a : F) : 0 ≤ a * a := by
  sorry

/-- One is strictly positive. -/
lemma zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < 1 := by

  sorry

/-- One is nonnegative. -/
lemma zero_le_one {F : Type u} [OrderedField F] : (0 : F) ≤ 1 := by
  sorry

/-- One is strictly positive. The same statement as `zero_lt_one`, under
the second name Mathlib gives it.

  0 < 1 -/
corollary one_pos {F : Type u} [OrderedField F] : (0 : F) < 1 := by
  sorry

/-- Every element is strictly below its successor.

  ∀ a : F,  a < a + 1 -/
lemma lt_add_one {F : Type u} [OrderedField F] (a : F) : a < a + 1 := by
  sorry

-- ## The sign of a product, both ways

/-- A product is positive exactly when the factors have the same strict sign.

  ∀ a b : F,  0 < a * b ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) -/
lemma mul_pos_iff {F : Type u} [OrderedField F] {a b : F} :
    0 < a * b ↔ 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := by
  sorry

/-- A product is negative exactly when the factors have opposite strict signs.

  ∀ a b : F,  a * b < 0 ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) -/
lemma mul_neg_iff {F : Type u} [OrderedField F] {a b : F} :
    a * b < 0 ↔ 0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b := by
  sorry

end Aim
