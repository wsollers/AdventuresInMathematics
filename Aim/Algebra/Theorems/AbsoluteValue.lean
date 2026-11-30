/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField

/-!
# Absolute Value

Statements about `abs`, which is defined in `Structures/Field.lean` by
`abs x = max x (-x)`.

Each statement below is given in English and in quantified form. The Lean
statement and proof are to be written beneath it.

Throughout, `F` is an ordered field, `x`, `y`, `a`, `ε` are elements of `F`,
and `|x|` denotes `abs x`. There is no `|x|` notation in Lean yet.
-/

namespace Aim

universe u

-- ## The triangle inequality

/-- The triangle inequality. -/
theorem abs_add_le {F : Type u} [OrderedField F] (x y : F) :
    abs (x + y) ≤ abs x + abs y := by
  sorry

-- ## Sign and value

/-
`abs_nonneg`

The absolute value of every element is non-negative.

  ∀ x : F,  0 ≤ |x|
-/

/-
`abs_of_nonneg`

The absolute value of a non-negative element is the element itself.

  ∀ x : F,  0 ≤ x → |x| = x
-/

/-
`abs_of_neg`

The absolute value of a negative element is its negation.

  ∀ x : F,  x < 0 → |x| = -x
-/

/-
`abs_eq_zero_iff`

An element has absolute value zero if and only if it is zero.

  ∀ x : F,  |x| = 0 ↔ x = 0
-/

/-
`abs_neg`

An element and its negation have the same absolute value.

  ∀ x : F,  |-x| = |x|
-/

/-
`abs_sub_comm`

The absolute value of a difference does not depend on the order of the two
terms.

  ∀ x y : F,  |x - y| = |y - x|
-/

-- ## Comparison with the element

/-
`le_abs_self`

Every element is at most its absolute value.

  ∀ x : F,  x ≤ |x|
-/

/-
`neg_le_abs_self`

The negation of every element is at most its absolute value.

  ∀ x : F,  -x ≤ |x|
-/

-- ## Absolute value and inequalities

/-
`abs_le_iff`

The absolute value of `x` is at most `a` if and only if `x` lies between
`-a` and `a`, endpoints included.

  ∀ x a : F,  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a
-/

/-
`abs_lt_iff`

The absolute value of `x` is less than `a` if and only if `x` lies strictly
between `-a` and `a`.

  ∀ x a : F,  |x| < a ↔ -a < x ∧ x < a
-/

/-
`abs_sub_lt_iff`

`x` is within distance `ε` of `y` if and only if `x` lies strictly between
`y - ε` and `y + ε`. This is the form in which limit definitions are used.

  ∀ x y ε : F,  |x - y| < ε ↔ y - ε < x ∧ x < y + ε
-/

/-
`abs_le_of_le_of_neg_le`

If both `x` and `-x` are at most `a`, then the absolute value of `x` is at
most `a`.

  ∀ x a : F,  x ≤ a → -x ≤ a → |x| ≤ a
-/

-- ## Absolute value and arithmetic

/-
`abs_mul`

The absolute value of a product is the product of the absolute values.

  ∀ x y : F,  |x * y| = |x| * |y|
-/

/-
`abs_sub_abs_le_abs_sub`  (reverse triangle inequality)

The distance between two absolute values is at most the distance between
the elements.

  ∀ x y : F,  | |x| - |y| | ≤ |x - y|
-/

-- ## The ε-principle for equality
--
-- The companion of `le_of_forall_pos_le_add` in `Theorems/OrderedField.lean`. That
-- one removes an `ε` from an inequality; this one removes it from a
-- distance. It is the last step in proving that a limit is unique.

/-- Two elements that are closer together than every positive `ε` are equal.

  ∀ x y : F,  (∀ ε : F, 0 < ε → |x - y| < ε) → x = y

Proof idea: by `le_of_forall_pos_le_add` twice, `x ≤ y` and `y ≤ x`; then
antisymmetry. Each use needs one half of `abs_sub_lt_iff`. -/
theorem eq_of_forall_pos_abs_sub_lt {F : Type u} [OrderedField F]
  {x y : F} (h : ∀ ε : F, 0 < ε → abs (x - y) < ε) : x = y := by
  sorry

-- ## Smoke tests

/-- `abs` is defined through `max`. -/
theorem abs_smoke_test {F : Type u} [OrderedField F] (x : F) :
    abs x = max x (-x) := by
  rfl

/-- The negative branch of `abs` is reachable with core's `if_pos`. -/
theorem abs_branch_pos_smoke_test {F : Type u} [OrderedField F] (x : F)
    (h : x ≤ -x) : abs x = -x := by
  show (if x ≤ -x then -x else x) = -x
  exact if_pos h

/-- The positive branch of `abs` is reachable with core's `if_neg`. -/
theorem abs_branch_neg_smoke_test {F : Type u} [OrderedField F] (x : F)
    (h : ¬ x ≤ -x) : abs x = x := by
  show (if x ≤ -x then -x else x) = x
  exact if_neg h

end Aim
