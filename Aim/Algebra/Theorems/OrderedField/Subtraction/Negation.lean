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
  have hadd := add_le_add_right h (-a)
  rw [IsZeroAdd.zero_add, IsAddNeg.add_neg] at hadd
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

end Aim
