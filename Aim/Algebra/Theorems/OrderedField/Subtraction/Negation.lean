/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Addition.AdditionSigns

/-!
# Negation and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- Negation reverses non-strict order. -/
lemma neg_le_neg {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) : -b ≤ -a := by
  sorry

/-- Negation reverses non-strict order. -/
lemma neg_le_neg_iff {F : Type u} [OrderedField F] (a b : F) :
    -a ≤ -b ↔ b ≤ a := by
  constructor
  . --
    intro h

    sorry
  . --

    sorry

/-- Negation reverses strict order. -/
lemma neg_lt_neg {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) : -b < -a := by
  have hlte := le_of_lt h
  have hneg := neg_le_neg hlte
  apply lt_of_le_of_ne (-b) (-a) hneg
  intro heq
  have hnegeq := congrArg (fun t : F => -t) heq
  rw [neg_neg, neg_neg] at hnegeq
  exact (ne_of_lt h) hnegeq.symm

/-- Negation reverses strict order. -/
lemma neg_lt_neg_iff {F : Type u} [OrderedField F] (a b : F) :
    -a < -b ↔ b < a := by
  sorry

/-- A negation is negative exactly when the original element is positive. -/
lemma neg_lt_zero {F : Type u} [OrderedField F] {a : F} :
    -a < 0 ↔ 0 < a := by
  sorry

/-- A negation is positive exactly when the original element is negative. -/
lemma neg_pos {F : Type u} [OrderedField F] {a : F} :
    0 < -a ↔ a < 0 := by
  sorry

/-- A negation is nonpositive exactly when the original element is nonnegative. -/
lemma neg_nonpos {F : Type u} [OrderedField F] {a : F} :
    -a ≤ 0 ↔ 0 ≤ a := by
  sorry

/-- A negation is nonnegative exactly when the original element is nonpositive. -/
lemma neg_nonneg {F : Type u} [OrderedField F] {a : F} :
    0 ≤ -a ↔ a ≤ 0 := by
  sorry

/-- A positive element has a negative negation. -/
corollary neg_neg_of_pos {F : Type u} [OrderedField F] {a : F}
    (h : 0 < a) : -a < 0 := by
  sorry

/-- A negative element has a positive negation. -/
lemma neg_pos_of_neg {F : Type u} [OrderedField F] {a : F}
  (h : a < 0) : 0 < -a := by
  have hpos := neg_pos.mpr h
  exact hpos

/-- A nonnegative element has a nonpositive negation. -/
lemma neg_nonpos_of_nonneg {F : Type u} [OrderedField F] {a : F}
    (h : 0 ≤ a) : -a ≤ 0 := by
  have hadd := add_le_add_left h (-a)
  rw [IsZeroAdd.zero_add, IsAddNegCancel.add_neg_cancel] at hadd
  exact hadd

/-- A nonpositive element has a nonnegative negation. -/
lemma neg_nonneg_of_nonpos {F : Type u} [OrderedField F] {a : F}
    (h : a ≤ 0) : 0 ≤ -a := by
  sorry

-- ## Moving a negation across `<`

/-- A negation on the left of `<` can be moved to the right.

  ∀ a b : F,  -a < b ↔ -b < a -/
lemma neg_lt {F : Type u} [OrderedField F] {a b : F} :
    -a < b ↔ -b < a := by
  sorry

/-- A negation on the right of `<` can be moved to the left.

  ∀ a b : F,  a < -b ↔ b < -a -/
lemma lt_neg {F : Type u} [OrderedField F] {a b : F} :
    a < -b ↔ b < -a := by
  sorry

/-- The negation of a nonnegative element is at most the element: zero sits
between `-a` and `a`.

  ∀ a : F,  0 ≤ a → -a ≤ a -/
lemma neg_le_self {F : Type u} [OrderedField F] {a : F}
    (h : 0 ≤ a) : -a ≤ a := by
  -- The negation of a nonnegative element is nonpositive.
  have hneg : -a ≤ 0 := neg_nonpos_of_nonneg h
  -- Chain `-a ≤ 0` and `0 ≤ a`.
  exact le_trans hneg h

/-- The negation of a positive element is strictly below the element.

  ∀ a : F,  0 < a → -a < a -/
lemma neg_lt_self {F : Type u} [OrderedField F] {a : F}
    (h : 0 < a) : -a < a := by
  sorry

-- ## Moving a negation across `≤` and `<`: the remaining forms

/-- A negation moves across `≤` from the left side to the right side.

  ∀ a b : F,  -a ≤ b ↔ -b ≤ a -/
lemma neg_le {F : Type u} [OrderedField F] {a b : F} :
    -a ≤ b ↔ -b ≤ a := by
  sorry

/-- A negation moves across `≤` from the right side to the left side.

  ∀ a b : F,  a ≤ -b ↔ b ≤ -a -/
lemma le_neg {F : Type u} [OrderedField F] {a b : F} :
    a ≤ -b ↔ b ≤ -a := by
  sorry

/-- One direction of `neg_le`.

  ∀ a b : F,  -a ≤ b → -b ≤ a -/
lemma neg_le_of_neg_le {F : Type u} [OrderedField F] {a b : F}
    (h : -a ≤ b) : -b ≤ a := by
  sorry

/-- One direction of `le_neg`.

  ∀ a b : F,  a ≤ -b → b ≤ -a -/
lemma le_neg_of_le_neg {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ -b) : b ≤ -a := by
  sorry

/-- One direction of `neg_lt`.

  ∀ a b : F,  -a < b → -b < a -/
lemma neg_lt_of_neg_lt {F : Type u} [OrderedField F] {a b : F}
    (h : -a < b) : -b < a := by
  sorry

/-- One direction of `lt_neg`.

  ∀ a b : F,  a < -b → b < -a -/
lemma lt_neg_of_lt_neg {F : Type u} [OrderedField F] {a b : F}
    (h : a < -b) : b < -a := by
  sorry

-- ## An element and its own negation, as equivalences

/-- The negation of an element is at most the element exactly when the element is nonnegative.

  ∀ a : F,  -a ≤ a ↔ 0 ≤ a -/
lemma neg_le_self_iff {F : Type u} [OrderedField F] {a : F} :
    -a ≤ a ↔ 0 ≤ a := by
  sorry

/-- The negation of an element is strictly below the element exactly when the element is positive.

  ∀ a : F,  -a < a ↔ 0 < a -/
lemma neg_lt_self_iff {F : Type u} [OrderedField F] {a : F} :
    -a < a ↔ 0 < a := by
  sorry

/-- An element is at most its negation exactly when the element is nonpositive.

  ∀ a : F,  a ≤ -a ↔ a ≤ 0 -/
lemma le_neg_self_iff {F : Type u} [OrderedField F] {a : F} :
    a ≤ -a ↔ a ≤ 0 := by
  sorry

/-- An element is strictly below its negation exactly when the element is negative.

  ∀ a : F,  a < -a ↔ a < 0 -/
lemma lt_neg_self_iff {F : Type u} [OrderedField F] {a : F} :
    a < -a ↔ a < 0 := by
  sorry

-- ## A negation against a sum

/-- `-a` is at most `b` exactly when `b + a` is nonnegative.

  ∀ a b : F,  -a ≤ b ↔ 0 ≤ b + a -/
lemma neg_le_iff_add_nonneg {F : Type u} [OrderedField F] {a b : F} :
    -a ≤ b ↔ 0 ≤ b + a := by
  sorry

/-- `-a` is strictly below `b` exactly when `b + a` is positive.

  ∀ a b : F,  -a < b ↔ 0 < b + a -/
lemma neg_lt_iff_pos_add {F : Type u} [OrderedField F] {a b : F} :
    -a < b ↔ 0 < b + a := by
  sorry

/-- `a` is strictly below `-b` exactly when `a + b` is negative.

  ∀ a b : F,  a < -b ↔ a + b < 0 -/
lemma lt_neg_iff_add_neg {F : Type u} [OrderedField F] {a b : F} :
    a < -b ↔ a + b < 0 := by
  sorry

/-- A negation on the left and a subtracted term on the right both move across `≤`.

  ∀ a b c : F,  -b ≤ a - c ↔ c ≤ a + b -/
lemma neg_le_sub_iff_le_add {F : Type u} [OrderedField F] {a b c : F} :
    -b ≤ a - c ↔ c ≤ a + b := by
  sorry

/-- A negated term in front of a sum moves across `≤` and loses its sign.

  ∀ a b c : F,  -b + a ≤ c ↔ a ≤ b + c -/
lemma neg_add_le_iff_le_add {F : Type u} [OrderedField F] {a b c : F} :
    -b + a ≤ c ↔ a ≤ b + c := by
  sorry

/-- A negated term in front of a sum on the right moves across `≤` and loses its sign.

  ∀ a b c : F,  b ≤ -a + c ↔ a + b ≤ c -/
lemma le_neg_add_iff_add_le {F : Type u} [OrderedField F] {a b c : F} :
    b ≤ -a + c ↔ a + b ≤ c := by
  sorry

/-- A negated term in front of a sum moves across `<` and loses its sign.

  ∀ a b c : F,  -b + a < c ↔ a < b + c -/
lemma neg_add_lt_iff_lt_add {F : Type u} [OrderedField F] {a b c : F} :
    -b + a < c ↔ a < b + c := by
  sorry

/-- A negated term in front of a sum on the right moves across `<` and loses its sign.

  ∀ a b c : F,  b < -a + c ↔ a + b < c -/
lemma lt_neg_add_iff_add_lt {F : Type u} [OrderedField F] {a b c : F} :
    b < -a + c ↔ a + b < c := by
  sorry

end Aim
