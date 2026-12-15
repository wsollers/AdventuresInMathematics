/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Multiplication.Signs

/-!
# Inverses and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- A positive element has a positive inverse. -/
lemma inv_pos_of_pos {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : 0 < a⁻¹ := by
  sorry

/-- A negative element has a negative inverse. -/
lemma inv_neg_of_neg {F : Type u} [OrderedField F] {a : F}
    (ha : a < 0) : a⁻¹ < 0 := by
  sorry

end Aim
