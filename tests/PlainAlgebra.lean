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
