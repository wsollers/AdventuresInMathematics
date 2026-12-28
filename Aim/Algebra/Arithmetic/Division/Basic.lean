/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Basic
import Aim.Algebra.Structures.Group

/-!
# The inverse and division

Each statement asks for the structure it works over, and no more.

| Kind | Statements | It asks for |
|---|---|---|
| a law | `mul_inv_cancel₀`, `mul_inv_eq_div` | its own class |
| a derivation, followed by the instance | `inv_mul_cancel` | exactly the laws its proof uses |
| a derived lemma of `x⁻¹` | `inv_mul_cancel₀`, `inv_unique`, `inv_unique_left`, `mul_left_cancel₀`, `mul_right_cancel₀` | `[CommGroupWithZero R]` |
| a derived lemma of `a / b` | `mul_div_cancel_right₀`, `mul_div_cancel_left₀`, `div_mul_cancel₀`, `mul_div_cancel₀`, `mul_eq_iff_eq_div`, `mul_eq_iff_eq_div_right` | `[CommGroupWithZero R] [Div R] [IsDivEqMulInv R]` |

A commutative group with zero is a commutative monoid with an absorbing
zero in which every element other than `0` has an inverse. It is in
`Aim/Algebra/Structures/Group.lean`, and a field is one. It has no division
of its own: a field's `/` is defined in `Aim/Algebra/Structures/Field.lean`
and used before a field is shown to be a commutative group with zero. So a
lemma of `a / b` asks for `[Div R] [IsDivEqMulInv R]` beside the structure.

`inv_mul_cancel₀` uses only commutativity and the inverse, and no lemma here
uses that `0` absorbs. They are stated for the structure all the same, as
the nearest one the ladder has.

The lemmas of division and order are in the other files of this folder.
-/

namespace Aim

universe u

/-- `a * a⁻¹ = 1` for nonzero `a`, in every structure where each nonzero
element has an inverse on the right. This is the inverse of a field. -/
theorem mul_inv_cancel₀ {R : Type u} [Zero R] [One R] [Mul R] [Inv R]
    [IsMulInvCancel R] (a : R) : a ≠ 0 → a * a⁻¹ = 1 := by
  exact IsMulInvCancel.mul_inv_cancel a

/-- Multiplication by an inverse is division. -/
corollary mul_inv_eq_div {R : Type u}
    [Mul R] [Inv R] [Div R] [IsDivEqMulInv R] (a b : R) :
    a * b⁻¹ = a / b := by
  rw [IsDivEqMulInv.div_eq_mul_inv]

-- | `corollary` | `inv_mul_cancel₀` | `x ≠ 0 → x⁻¹ * x = 1` | `mul_inv_cancel` (ax) | — |
corollary inv_mul_cancel₀ {R : Type u} [CommGroupWithZero R]
  (x : R) : x ≠ 0 → x⁻¹ * x = 1 := by
  intro hne0
  rw [IsMulComm.mul_comm]
  rw [IsMulInvCancel.mul_inv_cancel]
  exact hne0

/-- `x⁻¹ * x = 1`, for every `x`, when multiplication is commutative and
every element has an inverse on the right. This is the law of a group;
`inv_mul_cancel₀` is the law of a field, for nonzero `x`. -/
corollary inv_mul_cancel {R : Type u}
  [One R] [Mul R] [Inv R] [IsMulInv R] [IsMulComm R]
  (x : R) : x⁻¹ * x = 1 := by
  rw [IsMulComm.mul_comm]
  rw [IsMulInv.mul_inv]

/-- With commutativity, an inverse on the right for multiplication is an
inverse on the left. `inv_mul_cancel` is the proof. -/
instance {R : Type u} [One R] [Mul R] [Inv R] [IsMulInv R] [IsMulComm R] :
    IsInvMul R :=
  ⟨inv_mul_cancel⟩

-- | `proposition` | `inv_unique` (right) | `x ≠ 0 → x * y = 1 → y = x⁻¹` | `inv_unique_left` | Z b.2° |
proposition inv_unique {R : Type u} [CommGroupWithZero R]
  (x y : R) : x ≠ 0 → x * y = 1 → y = x⁻¹ := by
  intro hne0
  intro hxy
  have heq : x⁻¹ * (x * y) = x⁻¹ * 1 := congrArg (x⁻¹ * ·) hxy
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [inv_mul_cancel₀ x hne0] at heq
  rw [IsOneMul.one_mul] at heq
  rw [mul_one] at heq
  exact heq

-- | `proposition` | `inv_unique_left` | `x ≠ 0 → y * x = 1 → y = x⁻¹` | `inv_unique` | Z b.2° |
proposition inv_unique_left {R : Type u} [CommGroupWithZero R]
  (x y : R) : x ≠ 0 → y * x = 1 → y = x⁻¹ := by
  intro hxne0
  intro hyx
  have heq : (y * x) * x⁻¹ = 1 * x⁻¹ := congrArg (· * x⁻¹) hyx
  rw [IsMulAssoc.mul_assoc] at heq
  rw [IsMulComm.mul_comm x x⁻¹] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [mul_one] at heq
  rw [IsOneMul.one_mul] at heq
  exact heq

-- | `proposition` | `mul_left_cancel₀` | `x ≠ 0 → x * y = x * z → y = z` | `mul_right_cancel₀` | Z b.3° |
proposition mul_left_cancel₀ {R : Type u} [CommGroupWithZero R]
  (x y z : R) : x ≠ 0 → x * y = x * z → y = z := by
  intro hxne0
  intro hxy
  have heq : x⁻¹ * (x * y) = x⁻¹ * (x * z) := congrArg (x⁻¹ * ·) hxy
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [IsOneMul.one_mul] at heq
  rw [<-IsMulAssoc.mul_assoc] at heq
  rw [IsMulComm.mul_comm] at heq
  rw [inv_mul_cancel₀ x hxne0] at heq
  rw [mul_one] at heq
  exact heq

-- | `proposition` | `mul_right_cancel₀` | `x ≠ 0 → y * x = z * x → y = z` | `mul_left_cancel₀` | Z b.3° |
proposition mul_right_cancel₀ {R : Type u} [CommGroupWithZero R]
  (x y z : R) : x ≠ 0 → y * x = z * x → y = z := by
  intro hxne0
  intro hxy
  apply mul_left_cancel₀ x y z hxne0
  rw [IsMulComm.mul_comm x y, IsMulComm.mul_comm x z]
  exact hxy

-- | `lemma` | `mul_div_cancel_right₀` | `y ≠ 0 → x * y / y = x` | `mul_div_cancel_left₀` | — |
lemma mul_div_cancel_right₀ {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : x * y / y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel_left₀` | `y ≠ 0 → y * x / y = x` | `mul_div_cancel_right₀` | — |
lemma mul_div_cancel_left₀ {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
    (x y : R) (hy : y ≠ 0) : y * x / y = x := by
  rw [IsMulComm.mul_comm y x]
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `div_mul_cancel₀` | `y ≠ 0 → x / y * y = x` | `mul_div_cancel₀` | — |
lemma div_mul_cancel₀ {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : x / y * y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y⁻¹ y]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel₀` | `y ≠ 0 → y * (x / y) = x` | `div_mul_cancel₀` | — |
lemma mul_div_cancel₀ {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
  (x y : R) (hy : y ≠ 0) : y * (x / y) = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [<-IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y x]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `proposition` | `mul_eq_iff_eq_div` (left) | `a ≠ 0 → (a * x = b ↔ x = b / a)` | `mul_eq_iff_eq_div_right` | Z b.3° |
proposition mul_eq_iff_eq_div {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
  (a x b : R) : a ≠ 0 → (a * x = b ↔ x = b / a) := by
  intro hane0
  constructor
  . -- (⇒) divide both sides by a
    intro h
    have heq : a * x / a = b / a := congrArg (· / a) h
    rw [IsDivEqMulInv.div_eq_mul_inv] at heq
    rw [IsMulComm.mul_comm a x] at heq
    rw [IsMulAssoc.mul_assoc] at heq
    rw [IsMulInvCancel.mul_inv_cancel a hane0] at heq
    rw [mul_one] at heq
    exact heq
  . -- (⇐) multiply both sides by a
    intro h
    have heq : a * x = a * (b / a) := congrArg (fun t => a * t) h
    rw [mul_div_cancel₀ b a hane0] at heq
    exact heq

-- | `proposition` | `mul_eq_iff_eq_div_right` | `a ≠ 0 → (x * a = b ↔ x = b / a)` | `mul_eq_iff_eq_div` | Z b.3° |
proposition mul_eq_iff_eq_div_right {R : Type u}
  [CommGroupWithZero R] [Div R] [IsDivEqMulInv R]
  (a x b : R) : a ≠ 0 → (x * a = b ↔ x = b / a) := by
  intro hane0
  constructor
  . -- (⇒) multiply both sides by a⁻¹
    intro hxa
    have heq : x * a * a⁻¹ = b * a⁻¹ := congrArg (· * a⁻¹) hxa
    rw [IsMulAssoc.mul_assoc] at heq
    rw [IsMulInvCancel.mul_inv_cancel a hane0] at heq
    rw [mul_one] at heq
    rw [mul_inv_eq_div b a] at heq
    exact heq
  . -- (⇐) multiply both sides by a
    intro h
    have heq : x * a = b / a * a := congrArg (· * a) h
    rw [IsDivEqMulInv.div_eq_mul_inv b a] at heq
    rw [IsMulAssoc.mul_assoc] at heq
    rw [inv_mul_cancel₀ a hane0] at heq
    rw [mul_one] at heq
    exact heq

end Aim
