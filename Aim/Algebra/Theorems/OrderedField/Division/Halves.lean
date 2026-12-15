/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Division.Division
import Aim.Algebra.Numerals

/-!
# Halves and the ε-principle

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

-- ## Halves
--
-- Throughout, `F` is an ordered field, `x`, `y`, `ε` are elements of `F`,
-- and `2` is the numeral from `Numerals.lean`, equal to `1 + 1` by
-- `two_eq_one_add_one`.

/-- Two is positive.

  0 < 2 -/
corollary two_pos {F : Type u} [OrderedField F] :
    (0 : F) < 2 := by
  sorry

/-- One is strictly below two.

  1 < 2 -/
lemma one_lt_two {F : Type u} [OrderedField F] :
    (1 : F) < 2 := by
  sorry

/-- Half of a positive element is positive.

  ∀ ε : F,  0 < ε → 0 < ε / 2 -/
lemma half_pos {F : Type u} [OrderedField F] {ε : F}
    (h : 0 < ε) : 0 < ε / 2 := by
  sorry

/-- Every element is the sum of its two halves.

  ∀ x : F,  x / 2 + x / 2 = x -/
lemma add_halves {F : Type u} [OrderedField F] (x : F) :
    x / 2 + x / 2 = x := by
  sorry

/-- Half of a positive element is strictly below the element.

  ∀ x : F,  0 < x → x / 2 < x -/
lemma half_lt_self {F : Type u} [OrderedField F] {x : F}
    (h : 0 < x) : x / 2 < x := by
  sorry

/-- The midpoint of two distinct elements lies strictly between them. In
particular an ordered field has no two adjacent elements.

  ∀ x y : F,  x < y → x < (x + y) / 2 ∧ (x + y) / 2 < y -/
theorem midpoint_between {F : Type u} [OrderedField F] {x y : F}
    (h : x < y) : x < (x + y) / 2 ∧ (x + y) / 2 < y := by
  sorry

-- ## The ε-principle

/-- The ε-principle: if `x` exceeds `y` by at most `ε` for every positive
`ε`, then `x` is at most `y`.

  ∀ x y : F,  (∀ ε : F, 0 < ε → x ≤ y + ε) → x ≤ y

The worklist calls this `le_of_forall_pos_lt_add`. In Mathlib that name
belongs to the version with `x < y + ε` in the hypothesis, and this
statement is `le_of_forall_pos_le_add`. -/
theorem le_of_forall_pos_le_add {F : Type u} [OrderedField F] {x y : F}
    (h : ∀ ε : F, 0 < ε → x ≤ y + ε) : x ≤ y := by
  sorry

-- ## Halves and doubles: the remaining statements

/-- Twice an element is the element added to itself.

  ∀ x : F,  2 * x = x + x -/
lemma two_mul {F : Type u} [OrderedField F] (x : F) :
    2 * x = x + x := by
  sorry

/-- An element times two is the element added to itself.

  ∀ x : F,  x * 2 = x + x -/
lemma mul_two {F : Type u} [OrderedField F] (x : F) :
    x * 2 = x + x := by
  sorry

/-- Half of a nonnegative element is at most the element.

  ∀ x : F,  0 ≤ x → x / 2 ≤ x -/
lemma half_le_self {F : Type u} [OrderedField F] {x : F}
    (h : 0 ≤ x) : x / 2 ≤ x := by
  sorry

/-- An element less its half is its half.

  ∀ x : F,  x - x / 2 = x / 2 -/
lemma sub_half {F : Type u} [OrderedField F] (x : F) :
    x - x / 2 = x / 2 := by
  sorry

/-- The first of two elements is strictly below their midpoint exactly when it is strictly below the second.

  ∀ x y : F,  x < (x + y) / 2 ↔ x < y -/
lemma left_lt_add_div_two {F : Type u} [OrderedField F] {x y : F} :
    x < (x + y) / 2 ↔ x < y := by
  sorry

/-- The midpoint of two elements is strictly below the second exactly when the first is.

  ∀ x y : F,  (x + y) / 2 < y ↔ x < y -/
lemma add_div_two_lt_right {F : Type u} [OrderedField F] {x y : F} :
    (x + y) / 2 < y ↔ x < y := by
  sorry

/-- Between two elements in strict order there is a third: the order is dense.

`midpoint_between` names the element; this statement only asserts one.

  ∀ x y : F,  x < y → ∃ z : F, x < z ∧ z < y -/
lemma exists_between {F : Type u} [OrderedField F] {x y : F}
    (h : x < y) : ∃ z : F, x < z ∧ z < y := by
  sorry

/-- An element strictly below `y + ε` for every positive `ε` is at most `y`.

  ∀ x y : F,  (∀ ε : F, 0 < ε → x < y + ε) → x ≤ y -/
lemma le_of_forall_pos_lt_add {F : Type u} [OrderedField F] {x y : F}
    (h : ∀ ε : F, 0 < ε → x < y + ε) : x ≤ y := by
  sorry

end Aim
