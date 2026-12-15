/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Division.Halves

/-!
# Absolute Value

Statements about `abs`, which is defined in `Structures/Field.lean` by
`abs x = max x (-x)`.

Each statement is given in English and in quantified form in its docstring.
Some proofs remain open as learner exercises.

The statements are in order of dependence: each one comes after the
statements its usual proof uses, because a proof can use only what stands
above it. Move a statement if its proof turns out to need something else.

Throughout, `F` is an ordered field, `x`, `y`, `a`, `ε` are elements of `F`,
and `|x|` denotes `abs x`. There is no `|x|` notation in Lean yet.
-/

namespace Aim

universe u

-- ## Definition and evaluation
--
-- These come first so that the proofs below can use them to open up `abs`.

/-- `abs` is defined through `max`. -/
theorem abs_eq_max {F : Type u} [OrderedField F] (x : F) :
    abs x = max x (-x) := by
  rfl

/-- Absolute value is the negation when the element is at most its negation. -/
theorem abs_eq_neg_of_le_neg {F : Type u} [OrderedField F] (x : F)
    (h : x ≤ -x) : abs x = -x := by
  show (if x ≤ -x then -x else x) = -x
  exact if_pos h

/-- Absolute value is the element when it is not at most its negation. -/
theorem abs_eq_self_of_not_le_neg {F : Type u} [OrderedField F] (x : F)
    (h : ¬ x ≤ -x) : abs x = x := by
  show (if x ≤ -x then -x else x) = x
  exact if_neg h

-- ## Comparison with the element

/-- Every element is at most its absolute value.

  ∀ x : F,  x ≤ |x| -/
lemma le_abs_self {F : Type u} [OrderedField F] (x : F) :
    x ≤ abs x := by
  exact le_max_left x (-x)

/-- The negation of every element is at most its absolute value.

  ∀ x : F,  -x ≤ |x|

Mathlib's name for this is `neg_le_abs`; the name here is the twin of
`le_abs_self`. -/
lemma neg_le_abs_self {F : Type u} [OrderedField F] (x : F) :
    -x ≤ abs x := by
  exact le_max_right x (-x)

-- ## Sign and value

/-- The absolute value of a non-negative element is the element itself.

  ∀ x : F,  0 ≤ x → |x| = x -/
lemma abs_of_nonneg {F : Type u} [OrderedField F] {x : F}
    (h : 0 ≤ x) : abs x = x := by
  rw [abs]
  apply max_eq_left
  have hneg := neg_nonpos_of_nonneg h
  have htrans := le_trans hneg h
  exact htrans

/-- The absolute value of a negative element is its negation.

  ∀ x : F,  x < 0 → |x| = -x -/
lemma abs_of_neg {F : Type u} [OrderedField F] {x : F}
    (h : x < 0) : abs x = -x := by
  sorry

/-- The absolute value of a positive element is positive.

  ∀ x : F,  0 < x → 0 < |x| -/
lemma abs_pos_of_pos {F : Type u} [OrderedField F] {x : F}
    (h : 0 < x) : 0 < abs x := by
  sorry

/-- The absolute value of a negative element is positive.

  ∀ x : F,  x < 0 → 0 < |x| -/
lemma abs_pos_of_neg {F : Type u} [OrderedField F] {x : F}
    (h : x < 0) : 0 < abs x := by
  sorry

/-- The absolute value of zero is zero.

  |0| = 0 -/
theorem abs_zero {F : Type u} [OrderedField F] :
    abs (0 : F) = 0 := by
  rw [abs]
  apply max_eq_left
  rw [neg_zero]
  exact le_refl (0 : F)

/-- The absolute value of every element is non-negative.

  ∀ x : F,  0 ≤ |x| -/
proposition abs_nonneg {F : Type u} [OrderedField F] (x : F) :
    0 ≤ abs x := by
  by_cases hpos : 0 ≤ x
  . -- nonnegative case
    have hneg : -x ≤ 0 := neg_nonpos_of_nonneg hpos
    have hle : -x ≤ x := le_trans hneg hpos
    unfold abs
    rw [max_eq_left hle]
    exact hpos
  . -- negative case
    have hx : x < 0 := lt_of_not_ge hpos
    have hnx : 0 < -x := by aim_sub_order
    have hle : x ≤ -x := le_trans (le_of_lt hx) (le_of_lt hnx)
    unfold abs
    rw [max_eq_right hle]
    exact le_of_lt hnx

/-- An element has absolute value zero if and only if it is zero.

  ∀ x : F,  |x| = 0 ↔ x = 0

Mathlib's name for this is `abs_eq_zero`, without `_iff`. -/
proposition abs_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    abs x = 0 ↔ x = 0 := by
  constructor
  . intro h
    have hx := le_abs_self x
    have hneg := neg_le_abs_self x
    rw [h] at hx hneg
    have hnonneg := add_le_add_right hneg x
    rw [neg_add, IsZeroAdd.zero_add] at hnonneg
    exact le_antisymm hx hnonneg
  . intro h
    rw [h]
    exact abs_zero

/-- The absolute value of an element is positive exactly when the element
is not zero.

  ∀ x : F,  0 < |x| ↔ x ≠ 0 -/
lemma abs_pos {F : Type u} [OrderedField F] {x : F} :
    0 < abs x ↔ x ≠ 0 := by
  sorry

/-- An element and its negation have the same absolute value.

  ∀ x : F,  |-x| = |x| -/
lemma abs_neg {F : Type u} [OrderedField F] (x : F) :
    abs (-x) = abs x := by
  unfold abs
  rw [neg_neg]
  exact max_comm (-x) x

/-- The absolute value of a difference does not depend on the order of the
two terms.

  ∀ x y : F,  |x - y| = |y - x| -/
lemma abs_sub_comm {F : Type u} [OrderedField F] (x y : F) :
    abs (x - y) = abs (y - x) := by
  have h := abs_neg (x - y)
  rw [neg_sub] at h
  exact h.symm

-- ## Absolute value and inequalities

/-- If both `x` and `-x` are at most `a`, then the absolute value of `x` is
at most `a`.

  ∀ x a : F,  x ≤ a → -x ≤ a → |x| ≤ a

Mathlib has this as the two-way statement `abs_le'`. -/
lemma abs_le_of_le_of_neg_le {F : Type u} [OrderedField F] {x a : F}
    (hx : x ≤ a) (hneg : -x ≤ a) : abs x ≤ a := by
  exact max_le hx hneg

/-- The absolute value of `x` is at most `a` if and only if `x` lies between
`-a` and `a`, endpoints included.

  ∀ x a : F,  |x| ≤ a ↔ -a ≤ x ∧ x ≤ a

Mathlib's name for this is `abs_le`, without `_iff`. -/
proposition abs_le_iff {F : Type u} [OrderedField F] {x a : F} :
    abs x ≤ a ↔ -a ≤ x ∧ x ≤ a := by
  sorry

/-- The absolute value of `x` is less than `a` if and only if `x` lies
strictly between `-a` and `a`.

  ∀ x a : F,  |x| < a ↔ -a < x ∧ x < a

Mathlib's name for this is `abs_lt`, without `_iff`. -/
proposition abs_lt_iff {F : Type u} [OrderedField F] {x a : F} :
    abs x < a ↔ -a < x ∧ x < a := by
  sorry

/-- An element is strictly below an absolute value exactly when it is
strictly below the element or strictly below its negation.

  ∀ a x : F,  a < |x| ↔ a < x ∨ a < -x -/
lemma lt_abs {F : Type u} [OrderedField F] {a x : F} :
    a < abs x ↔ a < x ∨ a < -x := by
  sorry

/-- `x` is within distance `ε` of `y` if and only if `x` lies strictly
between `y - ε` and `y + ε`. This is the form in which limit definitions are
used.

  ∀ x y ε : F,  |x - y| < ε ↔ y - ε < x ∧ x < y + ε

Mathlib's lemma of the same name has a different right-hand side:
`x - y < ε ∧ y - x < ε`. -/
corollary abs_sub_lt_iff {F : Type u} [OrderedField F] {x y ε : F} :
    abs (x - y) < ε ↔ y - ε < x ∧ x < y + ε := by
  sorry

-- ## The triangle inequality

/-- The triangle inequality: the absolute value of a sum is at most the sum
of the absolute values.

  ∀ x y : F,  |x + y| ≤ |x| + |y| -/
theorem abs_add_le {F : Type u} [OrderedField F] (x y : F) :
    abs (x + y) ≤ abs x + abs y := by
  apply abs_le_of_le_of_neg_le
  . exact add_le_add (le_abs_self x) (le_abs_self y)
  . rw [neg_add_rev, IsAddComm.add_comm (-y) (-x)]
    exact add_le_add (neg_le_abs_self x) (neg_le_abs_self y)

-- ## Absolute value and arithmetic

/-- The absolute value of a product is the product of the absolute values.

  ∀ x y : F,  |x * y| = |x| * |y| -/
proposition abs_mul {F : Type u} [OrderedField F] (x y : F) :
    abs (x * y) = abs x * abs y := by
  sorry

/-- The reverse triangle inequality: the distance between two absolute
values is at most the distance between the elements.

  ∀ x y : F,  | |x| - |y| | ≤ |x - y|

The name has `abs` twice at the front because the left-hand side is an
absolute value of a difference of absolute values. It is Mathlib's name.
Without the first `abs` the name is Mathlib's for the weaker statement
`|x| - |y| ≤ |x - y|`. -/
corollary abs_abs_sub_abs_le_abs_sub {F : Type u} [OrderedField F] (x y : F) :
    abs (abs x - abs y) ≤ abs (x - y) := by
  sorry

-- ## The ε-principle for equality
--
-- The companion of `le_of_forall_pos_le_add` in `Theorems/OrderedField/Division/Halves.lean`.
-- That one removes an `ε` from an inequality; this one removes it from a
-- distance. It is the last step in proving that a limit is unique.

/-- Two elements that are closer together than every positive `ε` are equal.

  ∀ x y : F,  (∀ ε : F, 0 < ε → |x - y| < ε) → x = y

Proof idea: by `le_of_forall_pos_le_add` twice, `x ≤ y` and `y ≤ x`; then
antisymmetry. Each use needs one half of `abs_sub_lt_iff`. -/
theorem eq_of_forall_pos_abs_sub_lt {F : Type u} [OrderedField F]
  {x y : F} (h : ∀ ε : F, 0 < ε → abs (x - y) < ε) : x = y := by
  sorry

end Aim
