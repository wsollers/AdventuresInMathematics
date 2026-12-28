/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.Algebra.Arithmetic.Multiplication.Ring
import Aim.Algebra.Arithmetic.Multiplication.ZeroDivisors
import Aim.Algebra.Structures.Field

/-!
# Division with addition and negation

The lemmas of `a / b` and `x⁻¹` that also use `+`, `-x` or `a - b`. Each
asks for a field, `[Field F]`: the commutative ring gives the sum and the
negative, and the commutative group with zero gives the quotient.

All are open. Until 27 December 2026 they were in
`Aim/Algebra/Theorems/Field.lean`, with the lemmas that are now in
`Basic.lean`, `Multiplication/Ring.lean` and `Multiplication/ZeroDivisors.lean`.

This file imports those three, so it brings in every lemma of a field that
uses no order.
-/

namespace Aim

universe u

-- ## A quotient of a sum, a difference or a negative

/-- A negation comes out of a numerator.

  ∀ a b : F,  (-b) / a = -(b / a) -/
lemma neg_div {F : Type u} [Field F] (a b : F) :
    (-b) / a = -(b / a) := by
  sorry

/-- Division distributes over a sum in the numerator.

  ∀ a b c : F,  (a + b) / c = a / c + b / c -/
lemma add_div {F : Type u} [Field F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  sorry

/-- Division distributes over a difference in the numerator.

  ∀ a b c : F,  (a - b) / c = a / c - b / c -/
lemma sub_div {F : Type u} [Field F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  sorry

/-- Quotients with the same denominator subtract by subtracting numerators.

  ∀ a b c : F,  a / c - b / c = (a - b) / c -/
lemma div_sub_div_same {F : Type u} [Field F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  sorry

-- ## Sums of quotients

/-- Two quotients with nonzero denominators add over the product of the denominators.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → a / b + c / d = (a * d + b * c) / (b * d) -/
lemma div_add_div {F : Type u} [Field F] (a : F) {b : F} (c : F) {d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b + c / d = (a * d + b * c) / (b * d) := by
  sorry

/-- Two quotients with nonzero denominators subtract over the product of the denominators.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → a / b - c / d = (a * d - b * c) / (b * d) -/
lemma div_sub_div {F : Type u} [Field F] (a : F) {b : F} (c : F) {d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b - c / d = (a * d - b * c) / (b * d) := by
  sorry

/-- A sum that begins with the nonzero denominator splits off a one.

  ∀ a b : F,  b ≠ 0 → (b + a) / b = 1 + a / b -/
lemma same_add_div {F : Type u} [Field F] {a b : F}
    (h : b ≠ 0) : (b + a) / b = 1 + a / b := by
  sorry

/-- A difference that begins with the nonzero denominator splits off a one.

  ∀ a b : F,  b ≠ 0 → (b - a) / b = 1 - a / b -/
lemma same_sub_div {F : Type u} [Field F] {a b : F}
    (h : b ≠ 0) : (b - a) / b = 1 - a / b := by
  sorry

-- ## Negatives under an inverse or a denominator

/-- The inverse of the negation of a nonzero element is the negation of the inverse.

  ∀ a : F,  a ≠ 0 → (-a)⁻¹ = -a⁻¹ -/
lemma inv_neg {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) : (-a)⁻¹ = -a⁻¹ := by
  sorry

/-- A negation comes out of a nonzero denominator.

  ∀ a b : F,  b ≠ 0 → a / -b = -(a / b) -/
lemma div_neg {F : Type u} [Field F] (a : F) {b : F}
    (hb : b ≠ 0) : a / -b = -(a / b) := by
  sorry

end Aim
