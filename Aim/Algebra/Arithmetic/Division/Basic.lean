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
| a derived lemma of `x⁻¹` or of `a / b` | all the others | `[CommGroupWithZero R]` |

A commutative group with zero is a commutative monoid with an absorbing
zero and `0 ≠ 1`, in which every element other than `0` has an inverse. It
is in `Aim/Algebra/Structures/Group.lean`, which also defines its division:
`a / b` is `a * b⁻¹`. A field is one, so a field has these lemmas and this
division.

No law gives a value to `0⁻¹`. So a lemma whose proof would need one has a
hypothesis `≠ 0`, where Mathlib has none.

The lemmas that also use `+` or `-x` are in `Field.lean`. The lemmas of
division and order are in the other files of this folder.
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

/-- Division is multiplication by the inverse. The name is Mathlib's;
`mul_inv_eq_div` is the same law read the other way.

  ∀ a b : R,  a / b = a * b⁻¹ -/
lemma div_eq_mul_inv {R : Type u} [CommGroupWithZero R] (a b : R) :
    a / b = a * b⁻¹ := by
  rfl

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
  [CommGroupWithZero R]
  (x y : R) (hy : y ≠ 0) : x * y / y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel_left₀` | `y ≠ 0 → y * x / y = x` | `mul_div_cancel_right₀` | — |
lemma mul_div_cancel_left₀ {R : Type u}
  [CommGroupWithZero R]
    (x y : R) (hy : y ≠ 0) : y * x / y = x := by
  rw [IsMulComm.mul_comm y x]
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `div_mul_cancel₀` | `y ≠ 0 → x / y * y = x` | `mul_div_cancel₀` | — |
lemma div_mul_cancel₀ {R : Type u}
  [CommGroupWithZero R]
  (x y : R) (hy : y ≠ 0) : x / y * y = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y⁻¹ y]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `lemma` | `mul_div_cancel₀` | `y ≠ 0 → y * (x / y) = x` | `div_mul_cancel₀` | — |
lemma mul_div_cancel₀ {R : Type u}
  [CommGroupWithZero R]
  (x y : R) (hy : y ≠ 0) : y * (x / y) = x := by
  rw [IsDivEqMulInv.div_eq_mul_inv]
  rw [<-IsMulAssoc.mul_assoc]
  rw [IsMulComm.mul_comm y x]
  rw [IsMulAssoc.mul_assoc]
  rw [IsMulInvCancel.mul_inv_cancel y hy]
  rw [mul_one]

-- | `proposition` | `mul_eq_iff_eq_div` (left) | `a ≠ 0 → (a * x = b ↔ x = b / a)` | `mul_eq_iff_eq_div_right` | Z b.3° |
proposition mul_eq_iff_eq_div {R : Type u}
  [CommGroupWithZero R]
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
  [CommGroupWithZero R]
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

-- ## Cancelling a nonzero factor, as an equivalence

/-- A nonzero factor on the right can be cancelled from an equation, and
put back. The name is Mathlib's.

  ∀ a b c : R,  c ≠ 0 → (a * c = b * c ↔ a = b) -/
theorem mul_left_inj' {R : Type u} [CommGroupWithZero R] {a b c : R} (hc : c ≠ 0) :
    a * c = b * c ↔ a = b := by
  exact ⟨mul_right_cancel₀ c a b hc, congrArg (· * c)⟩

/-- A nonzero factor on the left can be cancelled from an equation, and put
back. The name is Mathlib's; `mul_left_inj'` is the same for a factor on the
right.

  ∀ a b c : R,  a ≠ 0 → (a * b = a * c ↔ b = c) -/
theorem mul_right_inj' {R : Type u} [CommGroupWithZero R] {a b c : R} (ha : a ≠ 0) :
    a * b = a * c ↔ b = c := by
  exact ⟨mul_left_cancel₀ a b c ha, congrArg (a * ·)⟩

-- ## The inverse of a nonzero element

/-- The inverse of a nonzero element is nonzero. -/
lemma inv_ne_zero {R : Type u} [CommGroupWithZero R] {a : R}
    (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have heq : a * a⁻¹ = a * 0 :=
    congrArg (fun x => a * x) h
  rw [mul_zero] at heq
  rw [IsMulInvCancel.mul_inv_cancel a ha] at heq
  have hzero_one : (0 : R) = 1 := heq.symm
  have hfalse := IsZeroNeOne.zero_ne_one hzero_one
  exact hfalse

-- ## Inverses: the statements that use no value of `0⁻¹`

/-- The inverse of one is one.

  (1 : R)⁻¹ = 1 -/
lemma inv_one {R : Type u} [CommGroupWithZero R] :
    (1 : R)⁻¹ = 1 := by
  sorry

/-- An inverse is a quotient of one.

  ∀ a : R,  a⁻¹ = 1 / a -/
lemma inv_eq_one_div {R : Type u} [CommGroupWithZero R] (a : R) :
    a⁻¹ = 1 / a := by
  sorry

/-- In a product equal to one, the first factor is the inverse of the second.

  ∀ a b : R,  a * b = 1 → a = b⁻¹ -/
lemma eq_inv_of_mul_eq_one_left {R : Type u} [CommGroupWithZero R] {a b : R}
    (h : a * b = 1) : a = b⁻¹ := by
  sorry

/-- In a product equal to one, the second factor is the inverse of the first.

  ∀ a b : R,  a * b = 1 → b = a⁻¹ -/
lemma eq_inv_of_mul_eq_one_right {R : Type u} [CommGroupWithZero R] {a b : R}
    (h : a * b = 1) : b = a⁻¹ := by
  sorry

/-- `eq_inv_of_mul_eq_one_left` with the equation written the other way.

  ∀ a b : R,  a * b = 1 → b⁻¹ = a -/
lemma inv_eq_of_mul_eq_one_left {R : Type u} [CommGroupWithZero R] {a b : R}
    (h : a * b = 1) : b⁻¹ = a := by
  sorry

/-- `eq_inv_of_mul_eq_one_right` with the equation written the other way.

  ∀ a b : R,  a * b = 1 → a⁻¹ = b -/
lemma inv_eq_of_mul_eq_one_right {R : Type u} [CommGroupWithZero R] {a b : R}
    (h : a * b = 1) : a⁻¹ = b := by
  sorry

-- ## Division: identities that use no value of `0⁻¹`

/-- A nonzero element divided by itself is one.

  ∀ a : R,  a ≠ 0 → a / a = 1 -/
lemma div_self {R : Type u} [CommGroupWithZero R] {a : R}
    (ha : a ≠ 0) : a / a = 1 := by
  sorry

/-- Dividing by one changes nothing.

  ∀ a : R,  a / 1 = a -/
lemma div_one {R : Type u} [CommGroupWithZero R] (a : R) :
    a / 1 = a := by
  sorry

/-- A quotient of one is an inverse.

  ∀ a : R,  1 / a = a⁻¹ -/
lemma one_div {R : Type u} [CommGroupWithZero R] (a : R) :
    1 / a = a⁻¹ := by
  sorry

/-- Zero divided by any element is zero.

  ∀ a : R,  0 / a = 0 -/
lemma zero_div {R : Type u} [CommGroupWithZero R] (a : R) :
    0 / a = 0 := by
  sorry

/-- Multiplying by a quotient of one is dividing.

  ∀ a b : R,  a * (1 / b) = a / b -/
lemma mul_one_div {R : Type u} [CommGroupWithZero R] (a b : R) :
    a * (1 / b) = a / b := by
  sorry

/-- The quotient of two nonzero elements is nonzero.

  ∀ a b : R,  a ≠ 0 → b ≠ 0 → a / b ≠ 0 -/
lemma div_ne_zero {R : Type u} [CommGroupWithZero R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  sorry

/-- A product divided is the first factor times the quotient of the second.

  ∀ a b c : R,  a * b / c = a * (b / c) -/
lemma mul_div_assoc {R : Type u} [CommGroupWithZero R] (a b c : R) :
    a * b / c = a * (b / c) := by
  sorry

/-- A factor behind a quotient moves into the numerator.

  ∀ a b c : R,  a / b * c = a * c / b -/
lemma div_mul_eq_mul_div {R : Type u} [CommGroupWithZero R] (a b c : R) :
    a / b * c = a * c / b := by
  simp only [div_eq_mul_inv]
  ac_rfl

/-- A factor of the numerator moves out behind the quotient.

  ∀ a b c : R,  a * b / c = a / c * b -/
lemma mul_div_right_comm {R : Type u} [CommGroupWithZero R] (a b c : R) :
    a * b / c = a / c * b := by
  sorry

-- ## Division: moving a nonzero denominator across `=`

/-- A nonzero denominator on the left of `=` moves across as a factor.

  ∀ a b c : R,  b ≠ 0 → (a / b = c ↔ a = c * b) -/
lemma div_eq_iff {R : Type u} [CommGroupWithZero R] {a b c : R}
    (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  calc
    _ ↔ a / b * b = c * b := (mul_left_inj' hb).symm
    _ ↔ _ := by rw [div_mul_cancel₀ a b hb]

/-- A nonzero denominator on the right of `=` moves across as a factor.

  ∀ a b c : R,  b ≠ 0 → (c = a / b ↔ c * b = a) -/
lemma eq_div_iff {R : Type u} [CommGroupWithZero R] {a b c : R}
    (hb : b ≠ 0) : c = a / b ↔ c * b = a := by
  calc
    _ ↔ c * b = a / b * b := (mul_left_inj' hb).symm
    _ ↔ _ := by rw [div_mul_cancel₀ a b hb]

/-- One direction of `eq_div_iff`.

  ∀ a b c : R,  c ≠ 0 → a * c = b → a = b / c -/
lemma eq_div_of_mul_eq {R : Type u} [CommGroupWithZero R] {a b c : R}
    (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  sorry

/-- One direction of `div_eq_iff`.

  ∀ a b c : R,  b ≠ 0 → a = c * b → a / b = c -/
lemma div_eq_of_eq_mul {R : Type u} [CommGroupWithZero R] {a b c : R}
    (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  sorry

/-- A quotient by a nonzero element is one exactly when numerator and denominator are equal.

  ∀ a b : R,  b ≠ 0 → (a / b = 1 ↔ a = b) -/
lemma div_eq_one_iff_eq {R : Type u} [CommGroupWithZero R] {a b : R}
    (hb : b ≠ 0) : a / b = 1 ↔ a = b := by
  sorry

/-- Two quotients with nonzero denominators are equal exactly when the cross products are.

  ∀ a b c d : R,  b ≠ 0 → d ≠ 0 → (a / b = c / d ↔ a * d = c * b) -/
lemma div_eq_div_iff {R : Type u} [CommGroupWithZero R] {a b c d : R}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b := by
  sorry

/-- A nonzero denominator can be cancelled from an equation of quotients,
and put back. The name is Mathlib's.

  ∀ a b c : R,  c ≠ 0 → (a / c = b / c ↔ a = b) -/
theorem div_left_inj' {R : Type u} [CommGroupWithZero R] {a b c : R} (hc : c ≠ 0) :
    a / c = b / c ↔ a = b := by
  rw [div_eq_iff hc, div_mul_cancel₀ b c hc]

-- ## Inverses and quotients of nonzero elements

/-- The inverse of the inverse of a nonzero element is the element.

  ∀ a : R,  a ≠ 0 → a⁻¹⁻¹ = a -/
lemma inv_inv {R : Type u} [CommGroupWithZero R] {a : R}
    (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  sorry

/-- The inverse of a product of nonzero elements is the product of the inverses.

  ∀ a b : R,  a ≠ 0 → b ≠ 0 → (a * b)⁻¹ = a⁻¹ * b⁻¹ -/
lemma mul_inv {R : Type u} [CommGroupWithZero R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  sorry

/-- The inverse of a quotient of nonzero elements is the quotient the other way up.

  ∀ a b : R,  a ≠ 0 → b ≠ 0 → (a / b)⁻¹ = b / a -/
lemma inv_div {R : Type u} [CommGroupWithZero R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : (a / b)⁻¹ = b / a := by
  sorry

/-- Dividing by two nonzero elements in turn is dividing by their product.

  ∀ a b c : R,  b ≠ 0 → c ≠ 0 → a / b / c = a / (b * c) -/
lemma div_div {R : Type u} [CommGroupWithZero R] (a : R) {b c : R}
    (hb : b ≠ 0) (hc : c ≠ 0) : a / b / c = a / (b * c) := by
  sorry

/-- Dividing by a quotient of nonzero elements multiplies by its denominator.

  ∀ a b c : R,  b ≠ 0 → c ≠ 0 → a / (b / c) = a * c / b -/
lemma div_div_eq_mul_div {R : Type u} [CommGroupWithZero R] (a : R) {b c : R}
    (hb : b ≠ 0) (hc : c ≠ 0) : a / (b / c) = a * c / b := by
  sorry

/-- Quotients with nonzero denominators multiply numerator by numerator and denominator by denominator.

  ∀ a b c d : R,  b ≠ 0 → d ≠ 0 → a / b * (c / d) = a * c / (b * d) -/
lemma div_mul_div_comm {R : Type u} [CommGroupWithZero R] (a : R) {b : R} (c : R) {d : R}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b * (c / d) = a * c / (b * d) := by
  sorry

/-- A nonzero factor in front of numerator and denominator cancels.

  ∀ a b c : R,  b ≠ 0 → c ≠ 0 → c * a / (c * b) = a / b -/
lemma mul_div_mul_left {R : Type u} [CommGroupWithZero R] (a : R) {b c : R}
    (hb : b ≠ 0) (hc : c ≠ 0) : c * a / (c * b) = a / b := by
  sorry

/-- A nonzero factor behind numerator and denominator cancels.

  ∀ a b c : R,  b ≠ 0 → c ≠ 0 → a * c / (b * c) = a / b -/
lemma mul_div_mul_right {R : Type u} [CommGroupWithZero R] (a : R) {b c : R}
    (hb : b ≠ 0) (hc : c ≠ 0) : a * c / (b * c) = a / b := by
  sorry

end Aim
