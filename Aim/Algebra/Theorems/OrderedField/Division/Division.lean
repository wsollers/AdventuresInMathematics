/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Division.Inverse
import Aim.Algebra.Theorems.OrderedField.Division.Rules

/-!
# Division and comparison

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

-- ## Division and comparison

/-- A quotient of positive elements is positive. -/
lemma div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  sorry

/-- A nonnegative element divided by a positive element is nonnegative. -/
lemma div_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  sorry

/-- Division by a positive element preserves and reflects non-strict order. -/
lemma div_le_div_iff_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c ≤ b / c ↔ a ≤ b := by
  sorry

/-- Division by a positive element preserves and reflects strict order. -/
lemma div_lt_div_iff_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c < b / c ↔ a < b := by
  sorry

/-- Division by a negative element reverses non-strict order. -/
lemma div_le_div_right_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a / c ≤ b / c ↔ b ≤ a := by
  sorry

/-- Division by a negative element reverses strict order. -/
lemma div_lt_div_right_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a / c < b / c ↔ b < a := by
  sorry

/-- A positive denominator can be moved across a non-strict inequality. -/
lemma div_le_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  sorry

/-- A positive denominator can be moved across a strict inequality. -/
lemma div_lt_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c < b ↔ a < b * c := by
  sorry

/-- A positive denominator on the right can be moved across non-strict order. -/
lemma le_div_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  sorry

/-- A positive denominator on the right can be moved across strict order. -/
lemma lt_div_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a < b / c ↔ a * c < b := by
  sorry

-- ## A negative quotient

/-- A negative element divided by a positive one is negative.

  ∀ a b : F,  a < 0 → 0 < b → a / b < 0 -/
lemma div_neg_of_neg_of_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  sorry

end Aim
