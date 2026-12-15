/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Multiplication.Multiplication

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
  have hlt := mul_lt_mul_of_neg_right  ha hb
  rw [zero_mul] at hlt
  exact hlt

/-- A positive element times a negative one is negative.

  ∀ a b : F,  0 < a → b < 0 → a * b < 0 -/
lemma mul_neg_of_pos_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hlt := mul_lt_mul_of_neg_right ha hb
  rw [zero_mul] at hlt
  exact hlt

/-- A negative element times a positive one is negative.

  ∀ a b : F,  a < 0 → 0 < b → a * b < 0 -/
lemma mul_neg_of_neg_of_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : a < (0 : F)) (hb : (0 : F) < b) : a * b < (0 : F) := by
  have h := mul_lt_mul_of_pos_left ha hb
  rw [mul_zero] at h
  rw [IsMulComm.mul_comm]
  exact h

-- ## Squares and one
--
-- The squares come first: `1` is the square `1 * 1`, so `zero_lt_one` can
-- use `mul_self_pos`.

/-- The square of a nonzero element is strictly positive. -/
lemma mul_self_pos {F : Type u} [OrderedField F] {a : F}
    (ha : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  . -- hpos : 0 < a
    have hans := (IsMulPos.mul_pos a a hpos) hpos
    exact hans
  . -- hpos : ¬ (0 < a)
    push_neg at hpos
    have hneg : a < 0 := lt_of_le_of_ne a 0 hpos ha
    have hans := mul_pos_of_neg_of_neg hneg hneg
    exact hans

/-- The square of any element is nonnegative. -/
lemma mul_self_nonneg {F : Type u} [OrderedField F] (a : F) :
    (0 : F) ≤ a * a := by
  by_cases ha : a = (0 : F)
  . rw [ha, mul_zero]
    exact le_refl (0 : F)
  . exact le_of_lt (mul_self_pos ha)

/-- One is strictly positive. -/
lemma zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : F)
  rw [IsOneMul.one_mul] at h1sq
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : F) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm


/-- One is nonnegative. -/
lemma zero_le_one {F : Type u} [OrderedField F] : (0 : F) ≤ 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : F)
  rw [IsOneMul.one_mul] at h1sq
  have hcontra := le_of_lt hcontra
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : F) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm

/-- One is strictly positive. The same statement as `zero_lt_one`, under
the second name Mathlib gives it.

  0 < 1 -/
corollary one_pos {F : Type u} [OrderedField F] : (0 : F) < 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : F)
  rw [IsOneMul.one_mul] at h1sq
  have hcases := lt_or_eq_of_le hcontra
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : F) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm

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
