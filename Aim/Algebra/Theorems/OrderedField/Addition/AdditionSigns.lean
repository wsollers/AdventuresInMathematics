/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Addition.Addition

/-!
# Signs and sums

The sign of a sum, and what adding a positive element to one side does.

`Addition.lean` adds the same element to both sides of an inequality, and no
sign is involved. Here an element is added to one side only, so its sign is a
hypothesis: `a < a + b` needs `0 < b`.

Ordered-field results, in namespace `Aim`. Throughout, `F` is an ordered
field and `a`, `b` are elements of `F`.
-/

namespace Aim

universe u

-- ## The sign of a sum

/-- The sum of two nonnegative elements is nonnegative.

  ∀ a b : F,  0 ≤ a → 0 ≤ b → 0 ≤ a + b -/
lemma add_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have hans := add_le_add ha hb
  rw [IsAddZero.add_zero] at hans
  exact hans

/-- The sum of two positive elements is positive.

  ∀ a b : F,  0 < a → 0 < b → 0 < a + b -/
lemma add_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
    have hans := add_lt_add ha hb
    rw [IsAddZero.add_zero] at hans
    exact hans

/-- A positive element plus a nonnegative one is positive.

  ∀ a b : F,  0 < a → 0 ≤ b → 0 < a + b -/
lemma add_pos_of_pos_of_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
    have hans := add_lt_add_of_le_of_lt hb ha
    rw [IsAddZero.add_zero] at hans
    rw [IsAddComm.add_comm]
    exact hans

/-- A nonnegative element plus a positive one is positive.

  ∀ a b : F,  0 ≤ a → 0 < b → 0 < a + b -/
lemma add_pos_of_nonneg_of_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have hans := add_lt_add_of_le_of_lt ha hb
  rw [IsAddZero.add_zero] at hans
  exact hans

/-- The sum of two nonpositive elements is nonpositive.

  ∀ a b : F,  a ≤ 0 → b ≤ 0 → a + b ≤ 0 -/
lemma add_nonpos {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have hans := add_le_add ha hb
  rw [IsZeroAdd.zero_add] at hans
  exact hans

/-- The sum of two negative elements is negative.

The axiom `a + -a = 0` is `IsAddNeg.add_neg`, a different statement. This
name is Mathlib's for the sign of a sum.

  ∀ a b : F,  a < 0 → b < 0 → a + b < 0 -/
lemma add_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have hans := add_lt_add ha hb
  rw [IsZeroAdd.zero_add] at hans
  exact hans

-- ## Adding a positive element to one side

/-- Adding a positive element on the right makes an element strictly larger.

  ∀ a b : F,  0 < b → a < a + b -/
lemma lt_add_of_pos_right {F : Type u} [OrderedField F] (a : F) {b : F}
    (h : 0 < b) : a < a + b := by
  have hadd := add_lt_add_left h a
  rw [IsAddZero.add_zero] at hadd
  exact hadd

/-- Adding a positive element on the left makes an element strictly larger.

  ∀ a b : F,  0 < b → a < b + a -/
lemma lt_add_of_pos_left {F : Type u} [OrderedField F] (a : F) {b : F}
    (h : 0 < b) : a < b + a := by
  have hadd := add_lt_add_right h a
  rw [IsZeroAdd.zero_add] at hadd
  exact hadd

end Aim
