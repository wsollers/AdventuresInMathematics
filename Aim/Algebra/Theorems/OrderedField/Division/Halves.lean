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

end Aim
