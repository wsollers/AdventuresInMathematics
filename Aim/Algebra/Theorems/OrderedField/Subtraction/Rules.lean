/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Addition.Rules

/-!
# Ordered-group rules for `aim_sub_order`

Translate both inequalities to comparisons with zero so the tactic can
prove a shift by normalizing the differences of their endpoints.
-/

namespace Aim

universe u

attribute [aim_ring] IsSubEqAddNeg.sub_eq_add_neg

section
variable {X : Type u}
  [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]

private theorem leDiff (a b : X) : a ≤ b ↔ 0 ≤ b + -a := by
  constructor
  · intro h
    simpa only [aim_ring] using add_le_add_left h (-a)
  · intro h
    simpa only [aim_ring] using add_le_add_left h a

private theorem ltDiff (a b : X) : a < b ↔ 0 < b + -a := by
  have shift : a + -a < b + -a ↔ a < b := by cancel_add
  simpa only [aim_ring] using shift.symm

theorem le_of_le_of_diff_eq {a b c d : X} (h : a ≤ b) (e : b + -a = d + -c) :
    c ≤ d := (leDiff c d).mpr (e ▸ (leDiff a b).mp h)

theorem lt_of_lt_of_diff_eq {a b c d : X} (h : a < b) (e : b + -a = d + -c) :
    c < d := (ltDiff c d).mpr (e ▸ (ltDiff a b).mp h)

end

end Aim
