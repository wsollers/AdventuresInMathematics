/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Negation

/-!
# Subtraction and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- Subtraction detects non-strict order. -/
lemma sub_nonneg {F : Type u} [OrderedField F] {a b : F} :
    0 ≤ a - b ↔ b ≤ a := by
  sorry

/-- Subtraction detects strict order. -/
lemma sub_pos {F : Type u} [OrderedField F] {a b : F} :
    0 < a - b ↔ b < a := by
  sorry

end Aim
