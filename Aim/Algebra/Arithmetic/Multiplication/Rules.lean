import Aim.Algebra.Arithmetic.Multiplication.Order
import Aim.Algebra.Theorems.OrderedField.Order.Rules
import Aim.Algebra.Numerals

/-! # Expanding products and cancelling signed or nonzero factors -/

namespace Aim

universe u

/-- A numeral from `2` upward is the numeral before it, plus `1`. With
distributivity this expands a coefficient such as `3` into three copies.

  ∀ n : Nat,  the literal `n + 2` is `numeral n + 1` -/
theorem ofNat_eq_numeral_add_one {F : Type u}
    [Add F] [One F]
    (n : Nat) : OfNat.ofNat (α := F) (n + 2) = (numeral n : F) + 1 := by
  rfl

attribute [aim_product] ofNat_eq_numeral_add_one numeral_zero numeral_succ
attribute [aim_product] IsMulAssoc.mul_assoc mul_left_comm IsMulComm.mul_comm
  IsMulAdd.mul_add IsAddMul.add_mul IsZeroMul.zero_mul IsMulZero.mul_zero
  IsOneMul.one_mul IsMulOne.mul_one neg_mul mul_neg

attribute [aim_expand] IsMulAdd.mul_add IsAddMul.add_mul mul_sub sub_mul

section
variable {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}

theorem mul_lt_mul_right_of_neg (hc : c < 0) : a * c < b * c ↔ b < a := by
  have hn : 0 < -c := by aim_sub_order
  have rev (x y : R) : -x < -y ↔ y < x := by aim_sub_order
  simpa only [mul_neg, rev] using (mul_lt_mul_iff_of_pos_right (a := -c) (b := b) (c := a) hn)

theorem mul_le_mul_right_of_neg (hc : c < 0) : a * c ≤ b * c ↔ b ≤ a :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_right_of_neg hc)

theorem mul_le_mul_iff_of_pos_right (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_iff_of_pos_right hc)

end

attribute [aim_factor_cancel] mul_left_inj' mul_lt_mul_iff_of_pos_right
  mul_lt_mul_right_of_neg mul_le_mul_iff_of_pos_right mul_le_mul_right_of_neg
  mul_right_inj' mul_lt_mul_iff_of_pos_left mul_lt_mul_left_of_neg mul_le_mul_left_of_neg
  mul_le_mul_iff_of_pos_left

end Aim
