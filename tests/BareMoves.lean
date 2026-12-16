import Aim.Algebra.Theorems.OrderedField.Addition.AdditionSigns

/-! # The adding and subtracting moves where no `Rules.lean` is imported

`Subtraction/Negation.lean` imports the addition lemmas and no rules file,
so the rule set `aim_ring` is empty there. The moves must still remove
`0 + x` and `x + 0` before they return. -/

open Aim

section
variable {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b : X)

example (h : a ≤ b) : -b ≤ -a := by
  subtract_both_sides a at h
  guard_hyp h : 0 ≤ b + -a
  subtract_both_sides b at h
  guard_hyp h :ₛ -b ≤ -a
  exact h
example (h : 0 < a) : -a < 0 := by
  subtract_both_sides a at h
  guard_hyp h :ₛ -a < 0
  exact h
example (h : a < 0) : 0 < -a := by
  add_both_sides (-a) at h
  guard_hyp h :ₛ 0 < -a
  exact h
example (h : -a ≤ b) : 0 ≤ b + a := by
  add_both_sides a at h
  guard_hyp h : 0 ≤ b + a
  exact h

-- A subtracted term cancels against the term added.
example (c : X) (h : -b ≤ a - c) : c ≤ a + b := by
  add_both_sides b at h
  guard_hyp h : 0 ≤ a + -c + b
  add_both_sides c at h
  guard_hyp h : c ≤ a + b
  exact h
example (c : X) (h : a - b ≤ c) : a ≤ c + b := by
  add_both_sides b at h
  guard_hyp h : a ≤ c + b
  exact h
-- Subtracting a negative term adds it.
example (h : a ≤ -b) : a + b ≤ 0 := by
  subtract_both_sides (-b) at h
  guard_hyp h : a + b ≤ 0
  exact h
end

-- ## Where the type has no negation

section
variable {X : Type} [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a b : X)

-- Nothing can be subtracted, and the move says so.
/--
error: add_both_sides: this type has no negation, so `(-a)` does not exist and nothing can be subtracted.
Where the type has cancellation, cancel in its place: `le_of_add_le_add_left : c + a ≤ c + b → a ≤ b`, `le_of_add_le_add_right : a + c ≤ b + c → a ≤ b`, and the same two with `lt`.
A side with no sum on it must first be written with a zero: `a` as `a + 0` by `IsAddZero.add_zero`, or as `0 + a` by `IsZeroAdd.zero_add`, read from right to left with `nth_rw`.
-/
#guard_msgs in
example (h : a ≤ a + b) : 0 ≤ b := by
  subtract_both_sides a at h

-- The same when the negative is written out.
example (h : a ≤ a + b) : 0 ≤ b := by
  fail_if_success add_both_sides (-a) at h
  nth_rw 1 [← IsAddZero.add_zero a] at h
  exact le_of_add_le_add_left h

-- Cancelling does it.
example (h : a ≤ a + b) : 0 ≤ b := by
  nth_rw 1 [← IsAddZero.add_zero a] at h
  exact le_of_add_le_add_left h
-- `cancel_add` needs no negation and no rules file.
example (h : a ≤ a + b) : 0 ≤ b := by
  cancel_add at h
  exact h
example (h : a ≤ b + a) : 0 ≤ b := by
  cancel_add at h
  exact h
example (h : a < a + b) : 0 < b := by
  cancel_add at h
  exact h
example (h : a + b ≤ a) : b ≤ 0 := by
  cancel_add at h
  exact h
example (h : b + a < a) : b < 0 := by
  cancel_add at h
  exact h
example (c : X) (h : a + c ≤ a + b) : c ≤ b := by
  cancel_add at h
  exact h
example (c : X) (h : c + a < b + a) : c < b := by
  cancel_add at h
  exact h
example (c : X) (h : a ≤ b + a + c) : 0 ≤ b + c := by
  cancel_add at h
  exact h
example (h : a ≤ b) : True := by
  fail_if_success cancel_add at h
  trivial
-- Adding still works.
example (h : 0 ≤ b) : a ≤ a + b := by
  add_both_sides a at h
  exact_comm h
end

-- A hypothesis that is not a comparison or an equation.
/--
error: add_both_sides: nothing was added. The hypothesis must be a comparison (≤ or <), an equation or a ≠, of a type with ordered addition, in a file that imports the addition lemmas.
-/
#guard_msgs in
example {X : Type} [AddCommGroup X] (a : X) (h : True) : True := by
  add_both_sides a at h
