import Aim.OrderTheory.Orders.TotalOrder

/-! # Recovering weak comparison from the reverse strict comparison -/

namespace Aim

universe u

theorem le_iff_of_reverse_lt_iff {F : Type u} [TotalOrder F] {a b c d : F}
    (h : b < a ↔ d < c) : a ≤ b ↔ c ≤ d := by
  rw [← not_lt b a, ← not_lt d c, h]

end Aim
