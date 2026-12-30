import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator
import Aim.Borrowed.Power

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
example (ha : a ≠ 0) :
    a * d ^ 2 + b * d + c = a * (d * d + b / a * d + c / a) := by
  aim_algebra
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

-- A comparison is found among several, wherever it stands in the context.
section
variable {F : Type} [OrderedField F] (a b c d e f g : F)

example (h : a + b ≤ c) (_other : d ≤ e) : a ≤ c - b := by aim_sub_order
example (_other : d ≤ e) (h : a + b ≤ c) : a ≤ c - b := by aim_sub_order
example (h : a + b < c) (_other : d < e) (_more : e ≤ f) : a < c - b := by aim_sub_order
example (h : a + b + c + e ≤ d) : a + e ≤ d - b - c := by aim_sub_order
example (_h : a ≤ b) : True := by
  fail_if_success have : b ≤ a := by aim_sub_order
  trivial
end

-- Chains of any length, in either direction, in any order of statement.
section
variable {F : Type} [OrderedField F] (a b c d e f g : F)

example (h1 : a < b) (h2 : b < c) (h3 : c < d) : a < d := by aim_order
example (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f) : a < f := by aim_order
example (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ d) (h4 : d ≤ e) (h5 : e ≤ f) (h6 : f ≤ g) :
    a < g := by aim_order
example (h1 : b ≥ a) (h2 : c > b) (h3 : d ≥ c) : d > a := by aim_order
example (h3 : c < d) (h1 : a < b) (_loop : b ≤ b) (h4 : d < e) (h2 : b < c) : a < e := by aim_order
example (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ a) : a = c := by aim_order
example (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ d) : d ≠ a := by aim_order
example (h1 : ¬ b < a) (h2 : ¬ c ≤ b) (h3 : c ≤ d) : a < d := by aim_order
example (_h1 : a ≤ b) (_h2 : b ≤ c) : True := by
  fail_if_success have : a < c := by aim_order
  trivial
example (_h1 : a < b) (_h2 : b < c) : True := by
  fail_if_success have : c < a := by aim_order
  trivial
end

-- A term is cancelled against its negative wherever the two stand.
section
variable {F : Type} [OrderedField F] (a b c d e x y m : F)

example (h : a - b + c = e) : a + c = e + b := by
  add_both_sides b at h
  exact h
example (h : b + a = e) : a = e - b := by
  subtract_both_sides b at h
  exact h
example (h : a + b + c + d ≤ e) : a + (c + d) ≤ e - b := by
  subtract_both_sides b at h
  exact h
example (h : b + a ≠ c + b + d) : a ≠ c + d := by
  subtract_both_sides b at h
  exact h
example (h : x * m + a + b = y) : a + b = y - x * m := by
  subtract_both_sides (x * m) at h
  exact h
example : a + c + d + e - a = c + d + e := by aim_algebra
example : a + b + c + d - c - a = b + d := by aim_algebra
example : True := by
  fail_if_success have : a + b = b + a + c := by aim_algebra
  trivial
end

-- A sum with a negative is written back as a subtraction.
section
variable {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b c : X)

example (h : c + -b < c + -a) : c - b < c - a := by
  fold_sub at h
  guard_hyp h :ₛ c - b < c - a
  exact h
example (h : c - b < c - a) : c + -b < c + -a := by
  fold_sub
  guard_target =ₛ c - b < c - a
  exact h
example (h : a < b) : c - b < c - a := by
  add_both_sides c at h
  subtract_both_sides a at h
  subtract_both_sides b at h
  fold_sub at h
  guard_hyp h :ₛ c - b < c - a
  exact h
example (h : a < b) : a < b := by
  fail_if_success fold_sub at h
  exact h
end

-- A hypothesis closes the goal when the two differ only in order and grouping.
section
variable {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b c d : X)

example (h : b + a ≤ c) : a + b ≤ c := by exact_comm h
example (h : a + (b + c) < d + a) : c + b + a < a + d := by exact_comm h
example (h : -a + c ≤ b) : c - a ≤ b := by exact_comm h
example (h : c - a ≤ b) : -a + c ≤ b := by exact_comm h
example (h : a + b = c) : b + a = c := by exact_comm h
example (h : a ≤ b) : a ≤ b := by exact_comm h
example (h : b ≤ c - a) : a + b ≤ c := by
  add_both_sides a at h
  exact_comm h
example (_h : a + b ≤ c) : True := by
  fail_if_success have : a + c ≤ b := by exact_comm _h
  fail_if_success have : c ≤ b + a := by exact_comm _h
  trivial
end

example {F : Type} [OrderedField F] (a b c : F) (h : a * b + c ≤ 0) : c + b * a ≤ 0 := by
  exact_comm h

-- Where `+` does not commute, the order of the terms is not ignored.
example {X : Type} [AddGroup X] (a b c : X) (_h : a + b = c) : True := by
  fail_if_success have : b + a = c := by exact_comm _h
  trivial

-- The sign of a constant built from numerals with `-`, `/` and `⁻¹`.
section
variable {F : Type} [OrderedField F] (a b c : F)

example : (0 : F) < 3 / 4 := by aim_sign
example : (-3 / 4 : F) < 0 := by aim_sign
example : (-1 : F) < 0 := by aim_sign
example : (3 / (-4) : F) < 0 := by aim_sign
example : (0 : F) < -3 / (-4) := by aim_sign
example : (0 : F) < (2 : F)⁻¹ := by aim_sign
example (hc : c < 0) : 0 < -c / 2 := by aim_sign
example : (-3 / 4 : F) ≠ 0 := by aim_side_condition
example : (0 : F) ≤ 3 / 4 := by aim_side_condition
example : True := by
  fail_if_success have : (0 : F) < -3 / 4 := by aim_sign
  fail_if_success have : (3 / 4 : F) < 0 := by aim_sign
  trivial

-- Multiplying by a signed fraction; a negative one turns the comparison round.
example (h : a ≤ b) : a * (1 / 2) ≤ b * (1 / 2) := by
  multiply_both_sides (1 / 2) at h
  exact h
example (h : a < b) : a * (3 / 4) < b * (3 / 4) := by
  multiply_both_sides (3 / 4) at h
  exact h
example (h : a < b) : b * (-3 / 4) < a * (-3 / 4) := by
  multiply_both_sides (-3 / 4) at h
  exact h
example (h : a ≤ b) : b * -2 ≤ a * -2 := by
  multiply_both_sides (-2) at h
  exact h
example (h : a = b) : a * (-3 / 4) = b * (-3 / 4) := by
  multiply_both_sides (-3 / 4) at h
  exact h
example (h : a ≠ b) : a * (-3 / 4) ≠ b * (-3 / 4) := by
  multiply_both_sides (-3 / 4) at h
  exact h
example (h : a / 3 < b) : a < b * 3 := by
  multiply_both_sides 3 at h
  exact h

-- Multiplying by -1 negates both sides.
example (h : a ≤ b) : -b ≤ -a := by
  multiply_both_sides (-1) at h
  exact h
example (h : a < b) : -b < -a := by
  multiply_both_sides (-1) at h
  exact h
example (h : a = b) : -a = -b := by
  multiply_both_sides (-1) at h
  exact h
end

-- Multiplying by -1 where there is no multiplication: an ordered additive group.
example {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b c d : X)
    (hab : a ≤ b) (hcd : c ≤ d) : a - d ≤ b - c := by
  multiply_both_sides (-1) at hcd
  have h := add_le_add hab hcd
  exact h

-- A numeral from 1 upward is positive in an ordered field, so it is nonzero.
section
variable {F : Type} [OrderedField F] (a b x y : F)

example (h : 2 * x = 6) : x = 6 / 2 := by
  divide_both_sides 2 at h
  exact h
example (h : x * 3 < y) : x < y / 3 := by
  divide_both_sides 3 at h
  exact h
example (h : x ≤ y) : x * 5 ≤ y * 5 := by
  multiply_both_sides 5 at h
  exact h
example (h : x < y) : x * 5 < y * 5 := by
  multiply_both_sides 5 at h
  exact h
example (h : a * 2 ≤ b * 2) : a ≤ b := by
  cancel_mul at h
  exact h
example (h : a / 2 < b) : a < b * 2 := by
  cross_multiply at h
  exact h
example (h : a = b) : a / 1 = b / 1 := by
  divide_both_sides 1 at h
  exact h
example (h : x = y) : x = y := by
  fail_if_success divide_both_sides (0 : F) at h
  exact h
end

-- In a field with no order a numeral may be zero, so division by it is refused.
example {K : Type} [Field K] (x : K) (h : 2 * x = 6) : 2 * x = 6 := by
  fail_if_success divide_both_sides 2 at h
  exact h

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

-- A hint is one step. The solver that would close this goal is not offered.
/--
info: No checked arithmetic hint found. Use help? at h to explore a move on a hypothesis.
---
info: Undo the subtraction on both sides.
  [apply] add_both_sides b at h
h becomes b ≤ a
-/
#guard_msgs in
example {F : Type} [OrderedField F] (a b : F) (h : 0 ≤ a - b) : b ≤ a := by
  help?
  help? at h
  add_both_sides b at h
  exact h
