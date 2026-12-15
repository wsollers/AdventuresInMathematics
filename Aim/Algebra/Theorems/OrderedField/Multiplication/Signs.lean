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

-- ## The sign of a product, with `≤`

/-- A nonnegative element times a nonpositive one is nonpositive.

  ∀ a b : F,  0 ≤ a → b ≤ 0 → a * b ≤ 0 -/
lemma mul_nonpos_of_nonneg_of_nonpos {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  sorry

/-- A nonpositive element times a nonnegative one is nonpositive.

  ∀ a b : F,  a ≤ 0 → 0 ≤ b → a * b ≤ 0 -/
lemma mul_nonpos_of_nonpos_of_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  sorry

/-- The product of two nonpositive elements is nonnegative.

  ∀ a b : F,  a ≤ 0 → b ≤ 0 → 0 ≤ a * b -/
lemma mul_nonneg_of_nonpos_of_nonpos {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  sorry

/-- A product is nonnegative exactly when both factors are nonnegative or both are nonpositive.

  ∀ a b : F,  0 ≤ a * b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 -/
lemma mul_nonneg_iff {F : Type u} [OrderedField F] {a b : F} :
    0 ≤ a * b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 := by
  sorry

/-- A product is nonpositive exactly when one factor is nonnegative and the other is nonpositive.

  ∀ a b : F,  a * b ≤ 0 ↔ 0 ≤ a ∧ b ≤ 0 ∨ a ≤ 0 ∧ 0 ≤ b -/
lemma mul_nonpos_iff {F : Type u} [OrderedField F] {a b : F} :
    a * b ≤ 0 ↔ 0 ≤ a ∧ b ≤ 0 ∨ a ≤ 0 ∧ 0 ≤ b := by
  sorry

/-- The factors of a positive product are both positive or both negative.

  ∀ a b : F,  0 < a * b → 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 -/
lemma pos_and_pos_or_neg_and_neg_of_mul_pos {F : Type u} [OrderedField F] {a b : F}
    (h : 0 < a * b) : 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := by
  sorry

/-- In a positive product, one factor is positive exactly when the other is.

  ∀ a b : F,  0 < a * b → (0 < a ↔ 0 < b) -/
lemma pos_iff_pos_of_mul_pos {F : Type u} [OrderedField F] {a b : F}
    (h : 0 < a * b) : 0 < a ↔ 0 < b := by
  sorry

-- ## Squares and order

/-- Squaring keeps `≤` between nonnegative elements.

  ∀ a b : F,  0 ≤ a → a ≤ b → a * a ≤ b * b -/
lemma mul_self_le_mul_self {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  sorry

/-- Squaring keeps `<` between nonnegative elements.

  ∀ a b : F,  0 ≤ a → a < b → a * a < b * b -/
lemma mul_self_lt_mul_self {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  sorry

/-- Nonnegative elements are in the same order as their squares, for `≤`.

  ∀ a b : F,  0 ≤ a → 0 ≤ b → (a ≤ b ↔ a * a ≤ b * b) -/
lemma mul_self_le_mul_self_iff {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a * a ≤ b * b := by
  sorry

/-- Nonnegative elements are in the same order as their squares, for `<`.

  ∀ a b : F,  0 ≤ a → 0 ≤ b → (a < b ↔ a * a < b * b) -/
lemma mul_self_lt_mul_self_iff {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b := by
  sorry

-- ## Multiplying by an element compared with one

/-- A nonnegative element does not go below when multiplied on the right by an element at least one.

  ∀ a b : F,  0 ≤ a → 1 ≤ b → a ≤ a * b -/
lemma le_mul_of_one_le_right {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  sorry

/-- A nonnegative element does not go below when multiplied on the left by an element at least one.

  ∀ a b : F,  0 ≤ b → 1 ≤ a → b ≤ a * b -/
lemma le_mul_of_one_le_left {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 ≤ b) (ha : 1 ≤ a) : b ≤ a * b := by
  sorry

/-- A nonnegative element does not go above when multiplied on the right by an element at most one.

  ∀ a b : F,  0 ≤ a → b ≤ 1 → a * b ≤ a -/
lemma mul_le_of_le_one_right {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : b ≤ 1) : a * b ≤ a := by
  sorry

/-- A nonnegative element does not go above when multiplied on the left by an element at most one.

  ∀ a b : F,  0 ≤ b → a ≤ 1 → a * b ≤ b -/
lemma mul_le_of_le_one_left {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 ≤ b) (ha : a ≤ 1) : a * b ≤ b := by
  sorry

/-- A positive element goes strictly above when multiplied on the right by an element above one.

  ∀ a b : F,  0 < a → 1 < b → a < a * b -/
lemma lt_mul_of_one_lt_right {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 1 < b) : a < a * b := by
  sorry

/-- A positive element goes strictly above when multiplied on the left by an element above one.

  ∀ a b : F,  0 < b → 1 < a → b < a * b -/
lemma lt_mul_of_one_lt_left {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) (ha : 1 < a) : b < a * b := by
  sorry

/-- A positive element goes strictly below when multiplied on the right by an element below one.

  ∀ a b : F,  0 < a → b < 1 → a * b < a -/
lemma mul_lt_of_lt_one_right {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : b < 1) : a * b < a := by
  sorry

/-- A positive element goes strictly below when multiplied on the left by an element below one.

  ∀ a b : F,  0 < b → a < 1 → a * b < b -/
lemma mul_lt_of_lt_one_left {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) (ha : a < 1) : a * b < b := by
  sorry

-- ## A product compared with one

/-- The product of two elements at least one is at least one.

  ∀ a b : F,  1 ≤ a → 1 ≤ b → 1 ≤ a * b -/
lemma one_le_mul_of_one_le_of_one_le {F : Type u} [OrderedField F] {a b : F}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  sorry

/-- The product of an element at most one and an element between zero and one is at most one.

  ∀ a b : F,  a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 -/
lemma mul_le_one₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  sorry

/-- An element at least one times an element above one is above one.

  ∀ a b : F,  1 ≤ a → 1 < b → 1 < a * b -/
lemma one_lt_mul_of_le_of_lt {F : Type u} [OrderedField F] {a b : F}
    (ha : 1 ≤ a) (hb : 1 < b) : 1 < a * b := by
  sorry

/-- An element above one times an element at least one is above one.

  ∀ a b : F,  1 < a → 1 ≤ b → 1 < a * b -/
lemma one_lt_mul_of_lt_of_le {F : Type u} [OrderedField F] {a b : F}
    (ha : 1 < a) (hb : 1 ≤ b) : 1 < a * b := by
  sorry

/-- A nonnegative element below one times an element at most one is below one.

  ∀ a b : F,  0 ≤ a → a < 1 → b ≤ 1 → a * b < 1 -/
lemma mul_lt_one_of_nonneg_of_lt_one_left {F : Type u} [OrderedField F] {a b : F}
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 := by
  sorry

/-- An element at most one times a nonnegative element below one is below one.

  ∀ a b : F,  a ≤ 1 → 0 ≤ b → b < 1 → a * b < 1 -/
lemma mul_lt_one_of_nonneg_of_lt_one_right {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 := by
  sorry

end Aim
