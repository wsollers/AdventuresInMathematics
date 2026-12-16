import Aim.Algebra.Theorems.OrderedField.Multiplication.Multiplication
import Aim.Algebra.Theorems.OrderedField.Order.Rules
import Aim.Algebra.Numerals

/-! # Expanding products and cancelling signed or nonzero factors -/

namespace Aim

universe u

/-- The first two factors of a product of three can change places. The
name is Mathlib's.

  ∀ a b c : F,  a * (b * c) = b * (a * c) -/
theorem mul_left_comm {F : Type u}
    [Mul F] [IsMulAssoc F] [IsMulComm F]
    (a b c : F) : a * (b * c) = b * (a * c) := by
  ac_rfl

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

theorem mul_left_inj' {F : Type u} [Field F] {a b c : F} (hc : c ≠ 0) :
    a * c = b * c ↔ a = b :=
  ⟨mul_right_cancel₀ c a b hc, congrArg (· * c)⟩

section
variable {F : Type u} [OrderedField F] {a b c : F}

theorem mul_lt_mul_right_of_neg (hc : c < 0) : a * c < b * c ↔ b < a := by
  have hn : 0 < -c := by aim_sub_order
  have rev (x y : F) : -x < -y ↔ y < x := by aim_sub_order
  simpa only [mul_neg, rev] using (mul_lt_mul_iff_of_pos_right (a := -c) (b := b) (c := a) hn)

theorem mul_le_mul_right_of_neg (hc : c < 0) : a * c ≤ b * c ↔ b ≤ a :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_right_of_neg hc)

theorem mul_le_mul_iff_of_pos_right (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  le_iff_of_reverse_lt_iff (mul_lt_mul_iff_of_pos_right hc)

/-- A nonzero factor on the left can be cancelled from an equation, and put
back. The name is Mathlib's; `mul_left_inj'` is the same for a factor on the
right. -/
theorem mul_right_inj' {K : Type u} [Field K] {a b c : K} (ha : a ≠ 0) :
    a * b = a * c ↔ b = c :=
  ⟨mul_left_cancel₀ a b c ha, congrArg (a * ·)⟩

private theorem cancel_lt_neg_left (hc : c < 0) :
    c * a < c * b ↔ b < a := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_lt_mul_right_of_neg hc

private theorem cancel_le_neg_left (hc : c < 0) :
    c * a ≤ c * b ↔ b ≤ a := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_le_mul_right_of_neg hc

private theorem cancel_le_pos_left (hc : 0 < c) :
    c * a ≤ c * b ↔ a ≤ b := by
  rw [IsMulComm.mul_comm c a, IsMulComm.mul_comm c b]
  exact mul_le_mul_iff_of_pos_right hc

end

attribute [aim_factor_cancel] mul_left_inj' mul_lt_mul_iff_of_pos_right
  mul_lt_mul_right_of_neg mul_le_mul_iff_of_pos_right mul_le_mul_right_of_neg
  mul_right_inj' mul_lt_mul_iff_of_pos_left cancel_lt_neg_left cancel_le_neg_left cancel_le_pos_left

end Aim
