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
  by_cases ha0 : (0 : F) = a
  . rw [← ha0, zero_mul]
    exact le_refl (0 : F)
  . by_cases hb0 : (0 : F) = b
    . rw [← hb0, mul_zero]
      exact le_refl (0 : F)
    . have hapos : 0 < a := lt_of_le_of_ne 0 a ha ha0
      have hbpos : 0 < b := lt_of_le_of_ne 0 b hb hb0
      exact le_of_lt (IsMulPos.mul_pos a b hapos hbpos)

/-- Multiplication by a positive right factor preserves `<`. -/
proposition mul_lt_mul_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hprod := IsMulPos.mul_pos (b - a) c hdiff hc
  rw [sub_mul] at hprod
  exact sub_pos.mp hprod

/-- Multiplication by a positive left factor preserves `<`. -/
proposition mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  -- `a < b` says that the difference `b - a` is positive.
  have hdiff : 0 < b - a := sub_pos.mpr hab
  -- The axiom: the product of two positive elements is positive.
  have hprod := IsMulPos.mul_pos c (b - a) hc hdiff
  -- Distribute `c` over the difference: `0 < c * b - c * a`.
  rw [mul_sub] at hprod
  -- A positive difference says the order again.
  exact sub_pos.mp hprod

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
  have hh := neg_pos_of_neg hc
  have ff := mul_lt_mul_of_pos_right hab hh
  rw [mul_neg, mul_neg] at ff
  have hrev := neg_lt_neg ff
  rw [neg_neg, neg_neg] at hrev
  exact hrev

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

-- ## Multiplying two inequalities, and cancelling a factor
--
-- Throughout, `F` is an ordered field and `a`, `b`, `c`, `d` are elements
-- of `F`.

/-- Multiplying a strict inequality by a non-strict one. The two sign
hypotheses are on the factors that stay fixed in each step.

  ∀ a b c d : F,  a < b → c ≤ d → 0 < c → 0 ≤ b → a * c < b * d -/
lemma mul_lt_mul {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a < b) (hcd : c ≤ d) (hc : 0 < c) (hb : 0 ≤ b) : a * c < b * d := by
  sorry

/-- Multiplying a non-strict inequality by a strict one.

  ∀ a b c d : F,  a ≤ b → c < d → 0 ≤ c → 0 < b → a * c < b * d -/
lemma mul_lt_mul' {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c < d) (hc : 0 ≤ c) (hb : 0 < b) : a * c < b * d := by
  sorry

/-- A nonnegative left factor can be cancelled from `<`.

  ∀ a b c : F,  a * b < a * c → 0 ≤ a → b < c -/
lemma lt_of_mul_lt_mul_left {F : Type u} [OrderedField F] {a b c : F}
    (h : a * b < a * c) (ha : 0 ≤ a) : b < c := by
  sorry

/-- A nonnegative right factor can be cancelled from `<`.

  ∀ a b c : F,  b * a < c * a → 0 ≤ a → b < c -/
lemma lt_of_mul_lt_mul_right {F : Type u} [OrderedField F] {a b c : F}
    (h : b * a < c * a) (ha : 0 ≤ a) : b < c := by
  sorry

/-- A positive left factor can be cancelled from `<`, both ways.

  ∀ a b c : F,  0 < a → (a * b < a * c ↔ b < c) -/
lemma mul_lt_mul_iff_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 < a) : a * b < a * c ↔ b < c := by
  sorry

/-- A positive right factor can be cancelled from `<`, both ways.

  ∀ a b c : F,  0 < a → (b * a < c * a ↔ b < c) -/
lemma mul_lt_mul_iff_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 < a) : b * a < c * a ↔ b < c := by
  sorry

end Aim
