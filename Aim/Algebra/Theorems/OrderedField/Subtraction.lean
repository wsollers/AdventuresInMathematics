/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Negation

/-!
# Subtraction and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- Subtraction detects non-strict order. -/
lemma sub_nonneg {F : Type u} [OrderedField F] {a b : F} :
    0 ≤ a - b ↔ b ≤ a := by
  sorry

/-- Subtraction detects strict order. -/
lemma sub_pos {F : Type u} [OrderedField F] {a b : F} :
    0 < a - b ↔ b < a := by
  sorry

/-- A difference is nonpositive exactly when the first element is at most
the second.

  ∀ a b : F,  a - b ≤ 0 ↔ a ≤ b -/
lemma sub_nonpos {F : Type u} [OrderedField F] {a b : F} :
    a - b ≤ 0 ↔ a ≤ b := by
  sorry

/-- A difference is negative exactly when the first element is strictly
below the second.

  ∀ a b : F,  a - b < 0 ↔ a < b -/
lemma sub_neg {F : Type u} [OrderedField F] {a b : F} :
    a - b < 0 ↔ a < b := by
  sorry

-- ## Subtracting from both sides, and moving a term across `<`
--
-- Throughout, `F` is an ordered field and `a`, `b`, `c`, `d` are elements
-- of `F`.

/-- Subtracting the same element from both sides preserves `<`.

  ∀ a b c : F,  a < b → a - c < b - c -/
lemma sub_lt_sub_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a - c < b - c := by
  sorry

/-- Subtracting both sides from the same element reverses `<`.

  ∀ a b c : F,  a < b → c - b < c - a -/
lemma sub_lt_sub_left {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : c - b < c - a := by
  sorry

/-- Subtracting a larger element from a smaller one gives less than
subtracting a smaller element from a larger one.

  ∀ a b c d : F,  a < b → c < d → a - d < b - c -/
lemma sub_lt_sub {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a < b) (hcd : c < d) : a - d < b - c := by
  sorry

/-- A subtracted term on the right of `<` moves to the left as an added term.

  ∀ a b c : F,  a < c - b ↔ a + b < c -/
lemma lt_sub_iff_add_lt {F : Type u} [OrderedField F] {a b c : F} :
    a < c - b ↔ a + b < c := by
  sorry

/-- A subtracted term on the left of `<` moves to the right as an added term.

  ∀ a b c : F,  a - c < b ↔ a < b + c -/
lemma sub_lt_iff_lt_add {F : Type u} [OrderedField F] {a b c : F} :
    a - c < b ↔ a < b + c := by
  sorry

end Aim
