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
