import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator

/-! # Elementary algebra moves and their sign conditions -/

open Aim

section
variable {F : Type} [Field F] (a b c d : F)

example : 2 * a + a = 3 * a := by aim_algebra
example : (a + b) * (c + d) = d * b + (a * c + (c * b + d * a)) := by aim_algebra
example : (a + b) * (a - b) = a * a - b * b := by aim_algebra
example (h : a ≠ b) (hc : c ≠ 0) : a * c ≠ b * c := by aim_algebra
example (h : a ≠ b) : b + c ≠ a + c := by aim_algebra
example (hc : c ≠ 0) : a / c * c = a := by aim_algebra
example (h : a = b) : a + c = b + c := by
  add_both_sides c at h
  exact h
example (h : a ≠ b) : a + c ≠ b + c := by
  add_both_sides c at h
  exact h
example (h : c + a ≠ c + b) : a ≠ b := by
  cancel_add at h
  exact h
example (hb : b ≠ 0) (hd : d ≠ 0) (h : a / b = c / d) : a * d = c * b := by
  cross_multiply at h
  exact h
example (hb : b ≠ 0) (hd : d ≠ 0) (h : c * b ≠ a * d) : a / b ≠ c / d := by
  cross_multiply
  exact Ne.symm h
example (hc : c ≠ 0) (h : a ≠ b) : a * c ≠ b * c := by
  multiply_both_sides c at h
  exact h
example (_h : a / b = c / d) : True := by
  fail_if_success have : a * d = c * b := by aim_algebra
  trivial
example (_h : a * c = b * c) : True := by
  fail_if_success have : a = b := by aim_algebra
  trivial
end

section
variable {F : Type} [OrderedField F] (a b c d : F)

example (ha : a ≥ 0) : abs a = a := by aim_abs
example (ha : a < 0) : abs a = -a := by aim_algebra
example : abs (-a) + abs (abs b) = abs b + abs a := by aim_algebra
example : abs a + abs b ≥ abs (a + b) := by aim_abs
example (h : abs a = 0) : a = 0 := by
  aim_abs at h
  exact h
example (_h : a ≤ b) : True := by
  fail_if_success have : abs a = a := by aim_algebra
  trivial
example : (a + b) / c = a / c + b / c := by aim_algebra
example (hab : a ≥ b) (hbc : b > c) : a > c := by aim_order
example (hab : a ≥ b) (hbc : b > c) : a > c := by aim_algebra
example (hab : a < b) : b ≠ a := by aim_order
example (hab : a ≥ b) (hne : b ≠ a) : a > b := by aim_order
example (hab : a ≥ b) (hba : b ≥ a) : a = b := by aim_order
example (h : a > b - c) : a + c > b := by
  add_both_sides c at h
  exact h
example (h : c + a ≥ c + b) : a ≥ b := by
  cancel_add at h
  exact h
example (h : a > b) (hc : c < 0) : a * c < b * c := by
  multiply_both_sides c at h
  exact h
example (h : a ≤ b) (hc : c < 0) : a * c ≥ b * c := by
  multiply_both_sides c at h
  exact h
example (h : c * a ≥ c * b) (hc : c < 0) : a ≤ b := by
  cancel_mul at h
  exact h
example (hb : 0 < b) (hd : 0 < d) (h : a / b > c / d) : a * d > c * b := by
  cross_multiply at h
  exact h
example (hb : b < 0) (hd : 0 < d) (h : a / b ≤ c / d) : a * d ≥ c * b := by
  cross_multiply at h
  exact h
example (hb : b < 0) (hd : d < 0) (h : a * d ≥ c * b) : a / b ≥ c / d := by aim_algebra
example (h : ¬ a < b) : a ≥ b := by aim_algebra
example (_h : a < b) : True := by
  fail_if_success have : a * c < b * c := by aim_algebra
  trivial
end

-- Step-by-step rearrangements of expressions, equations and inequalities.
section
variable {F : Type} [OrderedField F] (x y a b c m : F)

example (h : x * (a - b) + c = y) : x * a - x * b + c = y := by
  expand_products at h
  exact h

example (h : a * x + b * x ≤ c) : (a + b) * x ≤ c := by
  factor_common at h
  exact h

example : x * a - x * b = x * (a - b) := by factor_common

example (h : 2 * x + x + b = y) : 3 * x + b = y := by
  rewrite_expr (2 * x + x) as (3 * x) at h
  exact h

example : (a + b) * x = x * b + a * x := by
  rewrite_expr ((a + b) * x) as (x * b + a * x)

example (hm : m ≠ 0) (h : x * m + b = y) : x = (y - b) / m := by
  subtract_both_sides b at h
  divide_both_sides m at h
  exact h

example (hm : m < 0) (h : x * m + b ≤ y) : (y - b) / m ≤ x := by
  subtract_both_sides b at h
  divide_both_sides m at h
  exact h

example (hm : m < 0) (h : x * m > y) : x < y / m := by
  divide_both_sides m at h
  exact h

example (hm : 0 < m) (h : x * m ≥ y) : x ≥ y / m := by
  divide_both_sides m at h
  exact h

example (hm : m ≠ 0) (h : x * m ≠ y) : x ≠ y / m := by
  divide_both_sides m at h
  exact h

example (h : x < y) : x < y := by
  fail_if_success divide_both_sides m at h
  exact h

example (h : x = y) : x = y := by
  fail_if_success divide_both_sides (0 : F) at h
  fail_if_success rewrite_expr x as (x + 1) at h
  exact h
end

-- The suggestion must be replayable, and asking must leave the proof untouched.
/--
info: Prove each direction of the equivalence.
  [apply] constructor
Next goal: a < c - b → a + b < c
---
info: Introduce the next variable or hypothesis.
  [apply] intro h
Next goal: a + b < c
---
info: Undo the subtraction on both sides.
  [apply] add_both_sides b at h
h becomes a + b < c
-/
#guard_msgs in
example {F : Type} [OrderedField F] (a b c : F) : a < c - b ↔ a + b < c := by
  help?
  constructor
  · help?
    intro h
    help? at h
    add_both_sides b at h
    exact h
  · intro h
    subtract_both_sides b at h
    exact h

/--
info: No checked move found on this hypothesis. For a factor or denominator, check whether its sign or nonzero proof is available.
-/
#guard_msgs in
example {F : Type} [OrderedField F] (a b c : F) (h : a * c < b * c) : a * c < b * c := by
  help? at h
  exact h
