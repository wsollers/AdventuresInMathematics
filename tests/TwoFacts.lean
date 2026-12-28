import Aim.Algebra.Theorems.OrderedField.Subtraction.Subtraction
import Aim.Algebra.Theorems.OrderedField.Satisfies.IsOrderedAddMonoid

/-! # Two facts into one

`add_inequalities`, `subtract_inequalities`, `add_equations` and
`subtract_equations` combine two hypotheses, side by side. -/

open Aim

-- ## Adding, where there is no negation: the setting of `Addition/Signs.lean`

section
variable {X : Type} [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a b c d : X)

example (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by
  add_inequalities ha hb at h
  guard_hyp h : a + b < 0
  exact h
example (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  add_inequalities ha hb at h
  exact h
example (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  add_inequalities hab hcd at hab
  exact hab
example (hab : a < b) (hcd : c < d) : a + c < b + d := by
  add_inequalities hab hcd at h
  exact h
example (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  add_inequalities hab hcd at h
  exact h
example (hab : a = b) (hcd : c = d) : a + c = b + d := by
  add_equations hab hcd at h
  guard_hyp h : a + c = b + d
  exact h
example (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  add_equations ha hb at ha
  exact ha
-- An equation with a comparison is refused, and each move names the other.
example (hab : a = b) (hcd : c ≤ d) : True := by
  fail_if_success add_inequalities hab hcd at h
  fail_if_success add_equations hab hcd at h
  trivial
/--
error: add_inequalities needs two comparisons, each ≤ or <. For two equations use add_equations.
X : Type
inst✝² : AddCancelCommMonoid X
inst✝¹ : LinearOrder X
inst✝ : IsOrderedAddMonoid X
a b c d : X
hab : a = b
hcd : c = d
⊢ a + c = b + d
-/
#guard_msgs in
example (hab : a = b) (hcd : c = d) : a + c = b + d := by
  add_inequalities hab hcd at h
end

-- ## With negation

section
variable {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b c d x y : X)

-- The second comparison turns round.
example (hab : a ≤ b) (hcd : c ≤ d) : a - d ≤ b - c := by
  subtract_inequalities hab hcd at h
  guard_hyp h : a - d ≤ b - c
  exact h
example (hab : a < b) (hcd : c < d) : a - d < b - c := by
  subtract_inequalities hab hcd at hab
  exact hab
example (hab : a < b) (hcd : c ≤ d) : a - d < b - c := by
  subtract_inequalities hab hcd at h
  exact h
example (hab : a ≤ b) (hcd : c < d) : a - d < b - c := by
  subtract_inequalities hab hcd at h
  exact h
-- Zeros go.
example (hab : a ≤ b) (ha : 0 ≤ a) : 0 ≤ b := by
  subtract_inequalities hab ha at h
  guard_hyp h : 0 ≤ b
  exact h
example (hab : a ≤ b) (ha : 0 ≤ a) : -b ≤ 0 := by
  subtract_inequalities ha hab at h
  guard_hyp h : -b ≤ 0
  exact h
-- Opposites cancel when adding.
example (h₁ : a - b ≤ c) (h₂ : b ≤ d) : a ≤ c + d := by
  add_inequalities h₁ h₂ at h
  guard_hyp h : a ≤ c + d
  exact h
-- Equations: nothing turns round.
example (hab : a = b) (hcd : c = d) : a - c = b - d := by
  subtract_equations hab hcd at h
  guard_hyp h : a - c = b - d
  exact h
-- Elimination: add to remove `y`, subtract to remove `x`.
example (h₁ : x + y = c) (h₂ : x - y = d) : x + x = c + d := by
  add_equations h₁ h₂ at h
  guard_hyp h : x + x = c + d
  exact h
example (h₁ : x + y = c) (h₂ : x - y = d) : y + y = c - d := by
  subtract_equations h₁ h₂ at h
  guard_hyp h : y + y = c - d
  exact h
example (hab : a ≤ b) (hcd : c = d) : True := by
  fail_if_success subtract_inequalities hab hcd at h
  fail_if_success subtract_equations hab hcd at h
  trivial
end

-- ## In an ordered field, where the rule sets are filled

section
variable {F : Type} [OrderedField F] (a b c d : F)

example (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  add_inequalities hab hcd at h
  exact h
example (hab : a ≤ b) (hcd : c < d) : a - d < b - c := by
  subtract_inequalities hab hcd at h
  exact h
example (hab : a = b) (hcd : c = d) : a - c = b - d := by
  subtract_equations hab hcd at h
  exact h
end
