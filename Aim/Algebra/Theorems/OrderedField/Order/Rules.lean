import Aim.Algebra.Theorems.OrderedField.Order.Order

/-! # Rewrite negated comparisons in the opposite direction -/

attribute [aim_comparison] Aim.not_lt Aim.not_le

attribute [aim_order_step] Aim.le_refl Aim.le_of_lt Aim.ne_of_lt
  Aim.le_antisymm Aim.lt_of_le_of_ne Aim.lt_of_lt_of_le Aim.lt_of_le_of_lt Aim.lt_trans Aim.le_trans
