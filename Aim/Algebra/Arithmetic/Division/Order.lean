/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Division.Inverse
import Aim.Algebra.Arithmetic.Multiplication.Rules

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

/-- A positive denominator can be moved across a non-strict inequality. -/
lemma div_le_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  calc
    _ ↔ a / c * c ≤ b * c := (mul_le_mul_iff_of_pos_right hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ a c (Ne.symm (ne_of_lt hc))]

/-- A positive denominator can be moved across a strict inequality. -/
lemma div_lt_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c < b ↔ a < b * c := by
  calc
    _ ↔ a / c * c < b * c := (mul_lt_mul_iff_of_pos_right hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ a c (Ne.symm (ne_of_lt hc))]

/-- A positive denominator on the right can be moved across non-strict order. -/
lemma le_div_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  calc
    _ ↔ a * c ≤ b / c * c := (mul_le_mul_iff_of_pos_right hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (Ne.symm (ne_of_lt hc))]

/-- A positive denominator on the right can be moved across strict order. -/
lemma lt_div_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a < b / c ↔ a * c < b := by
  calc
    _ ↔ a * c < b / c * c := (mul_lt_mul_iff_of_pos_right hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (Ne.symm (ne_of_lt hc))]

-- ## A negative quotient

/-- A negative element divided by a positive one is negative.

  ∀ a b : F,  a < 0 → 0 < b → a / b < 0 -/
lemma div_neg_of_neg_of_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  sorry

-- ## The sign of a quotient: the remaining cases

/-- A positive element divided by a negative one is negative.

  ∀ a b : F,  0 < a → b < 0 → a / b < 0 -/
lemma div_neg_of_pos_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : b < 0) : a / b < 0 := by
  sorry

/-- A negative element divided by a negative one is positive.

  ∀ a b : F,  a < 0 → b < 0 → 0 < a / b -/
lemma div_pos_of_neg_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : b < 0) : 0 < a / b := by
  sorry

-- ## Dividing both sides, and dividing by both sides

/-- Above a positive element, the larger denominator gives the smaller quotient of one.

  ∀ a b : F,  0 < a → a ≤ b → 1 / b ≤ 1 / a -/
lemma one_div_le_one_div_of_le {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (h : a ≤ b) : 1 / b ≤ 1 / a := by
  sorry

/-- Above a positive element, the strictly larger denominator gives the strictly smaller quotient of one.

  ∀ a b : F,  0 < a → a < b → 1 / b < 1 / a -/
lemma one_div_lt_one_div_of_lt {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (h : a < b) : 1 / b < 1 / a := by
  sorry

/-- A nonnegative element divided by the larger of two positive denominators gives the smaller quotient.

  ∀ a b c : F,  0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c -/
lemma div_le_div_of_nonneg_left {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c := by
  sorry

/-- A positive element divided by the strictly larger of two positive denominators gives the strictly smaller quotient.

  ∀ a b c : F,  0 < a → 0 < c → c < b → a / b < a / c -/
lemma div_lt_div_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 < a) (hc : 0 < c) (h : c < b) : a / b < a / c := by
  sorry

/-- Dividing both sides of `<` by a positive element keeps it.

  ∀ a b c : F,  a < b → 0 < c → a / c < b / c -/
lemma div_lt_div_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : a / c < b / c := by
  sorry

/-- Quotients of one positive element by positive denominators are in the reverse order of the denominators, for `≤`.

  ∀ a b c : F,  0 < a → 0 < b → 0 < c → (a / b ≤ a / c ↔ c ≤ b) -/
lemma div_le_div_iff_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / b ≤ a / c ↔ c ≤ b := by
  sorry

/-- Quotients of one positive element by positive denominators are in the reverse order of the denominators, for `<`.

  ∀ a b c : F,  0 < a → 0 < b → 0 < c → (a / b < a / c ↔ c < b) -/
lemma div_lt_div_iff_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a / b < a / c ↔ c < b := by
  sorry

-- ## Moving a positive denominator across, as a factor in front
--
-- These four carry Mathlib's prime (`le_div_iff₀'`): the factor lands on the
-- left of `*`. `sub_le_iff_le_add'` is the same choice for `+`.

/-- A positive denominator on the right of `≤` moves across as a factor in front.

  ∀ a b c : F,  0 < c → (a ≤ b / c ↔ c * a ≤ b) -/
lemma le_div_iff₀' {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a ≤ b / c ↔ c * a ≤ b := by
  sorry

/-- A positive denominator on the left of `≤` moves across as a factor in front.

  ∀ a b c : F,  0 < c → (b / c ≤ a ↔ b ≤ c * a) -/
lemma div_le_iff₀' {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : b / c ≤ a ↔ b ≤ c * a := by
  sorry

/-- A positive denominator on the right of `<` moves across as a factor in front.

  ∀ a b c : F,  0 < c → (a < b / c ↔ c * a < b) -/
lemma lt_div_iff₀' {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a < b / c ↔ c * a < b := by
  sorry

/-- A positive denominator on the left of `<` moves across as a factor in front.

  ∀ a b c : F,  0 < c → (b / c < a ↔ b < c * a) -/
lemma div_lt_iff₀' {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : b / c < a ↔ b < c * a := by
  sorry

-- ## Moving a negative denominator across

/-- A negative denominator on the right of `≤` moves across as a factor and reverses the inequality.

  ∀ a b c : F,  c < 0 → (a ≤ b / c ↔ b ≤ a * c) -/
lemma le_div_iff_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a ≤ b / c ↔ b ≤ a * c := by
  calc
    _ ↔ b / c * c ≤ a * c := (mul_le_mul_right_of_neg hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (ne_of_lt hc)]

/-- A negative denominator on the left of `≤` moves across as a factor and reverses the inequality.

  ∀ a b c : F,  c < 0 → (b / c ≤ a ↔ a * c ≤ b) -/
lemma div_le_iff_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : b / c ≤ a ↔ a * c ≤ b := by
  calc
    _ ↔ a * c ≤ b / c * c := (mul_le_mul_right_of_neg hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (ne_of_lt hc)]

/-- A negative denominator on the right of `<` moves across as a factor and reverses the inequality.

  ∀ a b c : F,  c < 0 → (a < b / c ↔ b < a * c) -/
lemma lt_div_iff_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a < b / c ↔ b < a * c := by
  calc
    _ ↔ b / c * c < a * c := (mul_lt_mul_right_of_neg hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (ne_of_lt hc)]

/-- A negative denominator on the left of `<` moves across as a factor and reverses the inequality.

  ∀ a b c : F,  c < 0 → (b / c < a ↔ a * c < b) -/
lemma div_lt_iff_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : b / c < a ↔ a * c < b := by
  calc
    _ ↔ a * c < b / c * c := (mul_lt_mul_right_of_neg hc).symm
    _ ↔ _ := by rw [div_mul_cancel₀ b c (ne_of_lt hc)]

-- ## Dividing both sides by the same element
--
-- These four come after the lemmas that move a denominator across, because
-- their proofs cite them.

/-- Division by a positive element preserves and reflects non-strict order. -/
lemma div_le_div_iff_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c ≤ b / c ↔ a ≤ b := by
  rw [div_le_iff₀ hc, div_mul_cancel₀ b c (Ne.symm (ne_of_lt hc))]

/-- Division by a positive element preserves and reflects strict order. -/
lemma div_lt_div_iff_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a / c < b / c ↔ a < b := by
  rw [div_lt_iff₀ hc, div_mul_cancel₀ b c (Ne.symm (ne_of_lt hc))]

/-- Division by a negative element reverses non-strict order. -/
lemma div_le_div_right_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a / c ≤ b / c ↔ b ≤ a := by
  rw [div_le_iff_of_neg hc, div_mul_cancel₀ b c (ne_of_lt hc)]

/-- Division by a negative element reverses strict order. -/
lemma div_lt_div_right_of_neg {F : Type u} [OrderedField F] {a b c : F}
    (hc : c < 0) : a / c < b / c ↔ b < a := by
  rw [div_lt_iff_of_neg hc, div_mul_cancel₀ b c (ne_of_lt hc)]

-- ## A quotient compared with one, and with its numerator

/-- A quotient by a positive element is at most one exactly when the numerator is at most the denominator.

  ∀ a b : F,  0 < b → (a / b ≤ 1 ↔ a ≤ b) -/
lemma div_le_one {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) : a / b ≤ 1 ↔ a ≤ b := by
  sorry

/-- A quotient by a positive element is below one exactly when the numerator is below the denominator.

  ∀ a b : F,  0 < b → (a / b < 1 ↔ a < b) -/
lemma div_lt_one {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) : a / b < 1 ↔ a < b := by
  sorry

/-- A quotient by a positive element is at least one exactly when the denominator is at most the numerator.

  ∀ a b : F,  0 < b → (1 ≤ a / b ↔ b ≤ a) -/
lemma one_le_div {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) : 1 ≤ a / b ↔ b ≤ a := by
  sorry

/-- A quotient by a positive element is above one exactly when the denominator is below the numerator.

  ∀ a b : F,  0 < b → (1 < a / b ↔ b < a) -/
lemma one_lt_div {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) : 1 < a / b ↔ b < a := by
  sorry

/-- A nonnegative element does not go above when divided by an element at least one.

  ∀ a b : F,  0 ≤ a → 1 ≤ b → a / b ≤ a -/
lemma div_le_self {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  sorry

/-- A positive element goes strictly below when divided by an element above one.

  ∀ a b : F,  0 < a → 1 < b → a / b < a -/
lemma div_lt_self {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 1 < b) : a / b < a := by
  sorry

/-- A nonnegative element does not go below when divided by a positive element at most one.

  ∀ a b : F,  0 ≤ a → 0 < b → b ≤ 1 → a ≤ a / b -/
lemma le_div_self {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb₀ : 0 < b) (hb : b ≤ 1) : a ≤ a / b := by
  sorry

/-- A nonnegative denominator moves across `≤` as a factor, when the numerator is nonnegative.

No value of `0⁻¹` is used: when `c = 0` the conclusion is `a * 0 ≤ b`.

  ∀ a b c : F,  0 ≤ b → 0 ≤ c → a ≤ b / c → a * c ≤ b -/
lemma mul_le_of_le_div₀ {F : Type u} [OrderedField F] {a b c : F}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b / c) : a * c ≤ b := by
  sorry

-- ## Two statements of Mathlib, with a positive denominator
--
-- Mathlib has `div_le_div_of_nonneg_right`, with `0 ≤ c`, and `one_div_pos`,
-- an `↔` with no hypothesis. Both need `0⁻¹ = 0`. These are the forms that
-- hold here; the names say what is assumed.

/-- Dividing both sides of `≤` by a positive element keeps it.

  ∀ a b c : F,  a ≤ b → 0 < c → a / c ≤ b / c -/
lemma div_le_div_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  sorry

/-- One divided by a positive element is positive.

  ∀ a : F,  0 < a → 0 < 1 / a -/
lemma one_div_pos_of_pos {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : 0 < 1 / a := by
  sorry

end Aim
