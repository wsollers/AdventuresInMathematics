/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Theorems.Group
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic

/-!
# Lemmas about fields

The lemmas that assume a whole field. Those that need only some of the laws
are in `Aim/Algebra/Arithmetic/`, in the `Basic.lean` of each operation.

This file also declares that a field is a commutative ring, so a statement
made for `[CommRing X]` applies to a field. That a field is an abelian
group under `+` is declared with the class, in
`Aim/Algebra/Structures/Field.lean`.
-/

namespace Aim

universe u

-- ## Subtraction and division in a field

lemma sub_eq_add_neg {F : Type u} [Field F] (a b : F) :
    a - b = a + -b := by
  rfl

lemma div_eq_mul_inv {F : Type u} [Field F] (a b : F) :
    a / b = a * b⁻¹ := by
  rfl

-- ## Zero, negation and distributivity

/-- Multiplication by zero gives zero. -/
proposition mul_zero {F : Type u} [Field F] (a : F) : a * 0 = 0 := by
  have hdist := IsMulAdd.mul_add a (0 : F) 0
  have hdist := hdist.symm
  rw [IsZeroAdd.zero_add] at hdist
  have heq := congrArg (fun x => -(a * 0) + x) hdist
  rw [← IsAddAssoc.add_assoc] at heq
  rw [neg_add_cancel (a * 0)] at heq
  rw [IsZeroAdd.zero_add] at heq
  exact heq

/-- Zero multiplied by any element is zero. -/
proposition zero_mul {F : Type u} [Field F] (a : F) : 0 * a = 0 := by
  rw [IsMulComm.mul_comm]
  exact mul_zero a

/-- In a field zero is absorbing on the right. `mul_zero` is the proof. -/
instance {F : Type u} [Field F] : IsMulZero F :=
  ⟨mul_zero⟩

/-- In a field zero is absorbing on the left. `zero_mul` is the proof. -/
instance {F : Type u} [Field F] : IsZeroMul F :=
  ⟨zero_mul⟩

-- ## A field is a commutative ring

/-- A field is a commutative ring. No law is written here. The abelian
group under `+` is the instance above. Of the laws of a commutative
semiring, associativity and commutativity of `*`, the identity on the left
and distributivity from the left are axioms of `Field`; the identity on the
right and distributivity from the right are instances proved in
`Arithmetic/Multiplication/Basic.lean`; and that zero is absorbing is the
two instances just above. -/
instance {F : Type u} [Field F] : CommRing F :=
  { }

/-- A field is a commutative group with zero under `*`. No law is written
here. The commutative monoid and the absorbing zero are those of the
commutative ring above, and the inverse off zero is an axiom of `Field`. -/
instance {F : Type u} [Field F] : CommGroupWithZero F :=
  { }

/-- A negated left factor negates the product. -/
lemma neg_mul {F : Type u} [Field F] (a b : F) : (-a) * b = -(a * b) := by
  have h : b * 0 = 0 := mul_zero b
  nth_rewrite 1 [← IsAddNegCancel.add_neg_cancel a] at h
  rw [IsMulAdd.mul_add] at h
  have heq := congrArg (fun x => -(b * a) + x) h
  rw [← IsAddAssoc.add_assoc] at heq
  rw [add_zero] at heq
  rw [neg_add_cancel (b * a)] at heq
  rw [zero_add] at heq
  rw [IsMulComm.mul_comm] at heq
  nth_rewrite 2 [IsMulComm.mul_comm] at heq
  exact heq

/-- A negated right factor negates the product. -/
lemma mul_neg {F : Type u} [Field F] (a b : F) : a * (-b) = -(a * b) := by
  rw [IsMulComm.mul_comm]
  nth_rewrite 2 [IsMulComm.mul_comm]
  rw [neg_mul b a]

/-- The product of two negatives is the product of the originals. -/
proposition neg_mul_neg {F : Type u} [Field F] (a b : F) :
    (-a) * (-b) = a * b := by
  rw [neg_mul]
  rw [mul_neg]
  rw [neg_neg]

/-- Multiplication distributes over subtraction on the right. -/
lemma mul_sub {F : Type u} [Field F] (a b c : F) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg b c]
  rw [IsMulAdd.mul_add]
  rw [mul_neg]
  rw [sub_eq_add_neg (a * b) (a * c)]

/-- Multiplication distributes over subtraction on the left. -/
lemma sub_mul {F : Type u} [Field F] (a b c : F) :
    (a - b) * c = a * c - b * c := by
  rw [IsMulComm.mul_comm]
  nth_rewrite 2 [IsMulComm.mul_comm]
  nth_rewrite 3 [IsMulComm.mul_comm]
  rw [mul_sub  c a b]

/-- The inverse of a nonzero element is nonzero. -/
lemma inv_ne_zero {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have heq : a * a⁻¹ = a * 0 :=
    congrArg (fun x => a * x) h
  rw [mul_zero] at heq
  rw [IsMulInvCancel.mul_inv_cancel a ha] at heq
  have hzero_one : (0 : F) = 1 := heq.symm
  have hfalse := IsZeroNeOne.zero_ne_one hzero_one
  exact hfalse

-- ## Further field statements to translate and prove
--
-- Throughout, `F` is a field and `x`, `y`, `z` are elements of `F`.

/-
`mul_eq_zero_iff`  (a field has no zero divisors)

A product is zero if and only if at least one of its factors is zero.

  ∀ x y : F,  x * y = 0 ↔ x = 0 ∨ y = 0
-/

/-
`add_div`

Division distributes over addition in the numerator.

  ∀ x y z : F,  (x + y) / z = x / z + y / z

No hypothesis `z ≠ 0` is needed: division is multiplication by the inverse,
so the identity is an instance of distributivity.
-/

-- ## Negation and multiplication: the remaining identities

/-- Multiplying by minus one on the left negates.

  ∀ a : F,  (-1) * a = -a -/
lemma neg_one_mul {F : Type u} [Field F] (a : F) :
    (-1) * a = -a := by
  sorry

/-- Multiplying by minus one on the right negates.

  ∀ a : F,  a * (-1) = -a -/
lemma mul_neg_one {F : Type u} [Field F] (a : F) :
    a * (-1) = -a := by
  sorry

/-- A negation is a product with minus one.

  ∀ a : F,  -a = (-1) * a -/
lemma neg_eq_neg_one_mul {F : Type u} [Field F] (a : F) :
    -a = (-1) * a := by
  sorry

/-- The negation of a product is the product with the first factor negated.

  ∀ a b : F,  -(a * b) = (-a) * b -/
lemma neg_mul_eq_neg_mul {F : Type u} [Field F] (a b : F) :
    -(a * b) = (-a) * b := by
  sorry

/-- The negation of a product is the product with the second factor negated.

  ∀ a b : F,  -(a * b) = a * (-b) -/
lemma neg_mul_eq_mul_neg {F : Type u} [Field F] (a b : F) :
    -(a * b) = a * (-b) := by
  sorry

/-- A negation moves from one factor to the other.

  ∀ a b : F,  (-a) * b = a * (-b) -/
lemma neg_mul_comm {F : Type u} [Field F] (a b : F) :
    (-a) * b = a * (-b) := by
  sorry

-- ## Reordering multiplication

/-- The last two of three factors exchange.

  ∀ a b c : F,  a * b * c = a * c * b -/
lemma mul_right_comm {F : Type u} [Field F] (a b c : F) :
    a * b * c = a * c * b := by
  sorry

/-- The two middle factors of a product of two products exchange.

  ∀ a b c d : F,  a * b * (c * d) = a * c * (b * d) -/
lemma mul_mul_mul_comm {F : Type u} [Field F] (a b c d : F) :
    a * b * (c * d) = a * c * (b * d) := by
  sorry

-- ## A field has no zero divisors

/-- A product is zero exactly when a factor is zero.

  ∀ a b : F,  a * b = 0 ↔ a = 0 ∨ b = 0 -/
lemma mul_eq_zero {F : Type u} [Field F] {a b : F} :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  sorry

/-- `mul_eq_zero` with the equation written the other way.

  ∀ a b : F,  0 = a * b ↔ a = 0 ∨ b = 0 -/
lemma zero_eq_mul {F : Type u} [Field F] {a b : F} :
    0 = a * b ↔ a = 0 ∨ b = 0 := by
  sorry

/-- The product of two nonzero elements is nonzero.

  ∀ a b : F,  a ≠ 0 → b ≠ 0 → a * b ≠ 0 -/
lemma mul_ne_zero {F : Type u} [Field F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  sorry

/-- A product is nonzero exactly when both factors are.

  ∀ a b : F,  a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 -/
lemma mul_ne_zero_iff {F : Type u} [Field F] {a b : F} :
    a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  sorry

/-- A square is zero exactly when the element is.

  ∀ a : F,  a * a = 0 ↔ a = 0 -/
lemma mul_self_eq_zero {F : Type u} [Field F] {a : F} :
    a * a = 0 ↔ a = 0 := by
  sorry

/-- A product whose first factor is zero is zero.

  ∀ a b : F,  a = 0 → a * b = 0 -/
lemma mul_eq_zero_of_left {F : Type u} [Field F]
    {a : F} (h : a = 0) (b : F) : a * b = 0 := by
  sorry

/-- A product whose second factor is zero is zero.

  ∀ a b : F,  b = 0 → a * b = 0 -/
lemma mul_eq_zero_of_right {F : Type u} [Field F] (a : F) {b : F}
    (h : b = 0) : a * b = 0 := by
  sorry

/-- Two elements have the same square exactly when they are equal or negations of each other.

  ∀ a b : F,  a * a = b * b ↔ a = b ∨ a = -b -/
lemma mul_self_eq_mul_self_iff {F : Type u} [Field F] {a b : F} :
    a * a = b * b ↔ a = b ∨ a = -b := by
  sorry

/-- The square of an element is one exactly when the element is one or minus one.

  ∀ a : F,  a * a = 1 ↔ a = 1 ∨ a = -1 -/
lemma mul_self_eq_one_iff {F : Type u} [Field F] {a : F} :
    a * a = 1 ↔ a = 1 ∨ a = -1 := by
  sorry

-- ## Inverses: the statements that use no value of `0⁻¹`
--
-- A field here asks `a * a⁻¹ = 1` of the nonzero elements only, so `0⁻¹`
-- has no known value. Mathlib takes `0⁻¹ = 0`. The statements of Mathlib
-- that need that value are not in this file.

/-- The inverse of one is one.

  (1 : F)⁻¹ = 1 -/
lemma inv_one {F : Type u} [Field F] :
    (1 : F)⁻¹ = 1 := by
  sorry

/-- An inverse is a quotient of one.

  ∀ a : F,  a⁻¹ = 1 / a -/
lemma inv_eq_one_div {F : Type u} [Field F] (a : F) :
    a⁻¹ = 1 / a := by
  sorry

/-- In a product equal to one, the first factor is the inverse of the second.

  ∀ a b : F,  a * b = 1 → a = b⁻¹ -/
lemma eq_inv_of_mul_eq_one_left {F : Type u} [Field F] {a b : F}
    (h : a * b = 1) : a = b⁻¹ := by
  sorry

/-- In a product equal to one, the second factor is the inverse of the first.

  ∀ a b : F,  a * b = 1 → b = a⁻¹ -/
lemma eq_inv_of_mul_eq_one_right {F : Type u} [Field F] {a b : F}
    (h : a * b = 1) : b = a⁻¹ := by
  sorry

/-- `eq_inv_of_mul_eq_one_left` with the equation written the other way.

  ∀ a b : F,  a * b = 1 → b⁻¹ = a -/
lemma inv_eq_of_mul_eq_one_left {F : Type u} [Field F] {a b : F}
    (h : a * b = 1) : b⁻¹ = a := by
  sorry

/-- `eq_inv_of_mul_eq_one_right` with the equation written the other way.

  ∀ a b : F,  a * b = 1 → a⁻¹ = b -/
lemma inv_eq_of_mul_eq_one_right {F : Type u} [Field F] {a b : F}
    (h : a * b = 1) : a⁻¹ = b := by
  sorry

-- ## Division: identities that use no value of `0⁻¹`

/-- A nonzero element divided by itself is one.

  ∀ a : F,  a ≠ 0 → a / a = 1 -/
lemma div_self {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) : a / a = 1 := by
  sorry

/-- Dividing by one changes nothing.

  ∀ a : F,  a / 1 = a -/
lemma div_one {F : Type u} [Field F] (a : F) :
    a / 1 = a := by
  sorry

/-- A quotient of one is an inverse.

  ∀ a : F,  1 / a = a⁻¹ -/
lemma one_div {F : Type u} [Field F] (a : F) :
    1 / a = a⁻¹ := by
  sorry

/-- Zero divided by any element is zero.

  ∀ a : F,  0 / a = 0 -/
lemma zero_div {F : Type u} [Field F] (a : F) :
    0 / a = 0 := by
  sorry

/-- Multiplying by a quotient of one is dividing.

  ∀ a b : F,  a * (1 / b) = a / b -/
lemma mul_one_div {F : Type u} [Field F] (a b : F) :
    a * (1 / b) = a / b := by
  sorry

/-- The quotient of two nonzero elements is nonzero.

  ∀ a b : F,  a ≠ 0 → b ≠ 0 → a / b ≠ 0 -/
lemma div_ne_zero {F : Type u} [Field F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  sorry

/-- A negation comes out of a numerator.

  ∀ a b : F,  (-b) / a = -(b / a) -/
lemma neg_div {F : Type u} [Field F] (a b : F) :
    (-b) / a = -(b / a) := by
  sorry

/-- Division distributes over a sum in the numerator.

  ∀ a b c : F,  (a + b) / c = a / c + b / c -/
lemma add_div {F : Type u} [Field F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  sorry

/-- Division distributes over a difference in the numerator.

  ∀ a b c : F,  (a - b) / c = a / c - b / c -/
lemma sub_div {F : Type u} [Field F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  sorry

/-- Quotients with the same denominator subtract by subtracting numerators.

  ∀ a b c : F,  a / c - b / c = (a - b) / c -/
lemma div_sub_div_same {F : Type u} [Field F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  sorry

/-- A product divided is the first factor times the quotient of the second.

  ∀ a b c : F,  a * b / c = a * (b / c) -/
lemma mul_div_assoc {F : Type u} [Field F] (a b c : F) :
    a * b / c = a * (b / c) := by
  sorry

/-- A factor behind a quotient moves into the numerator.

  ∀ a b c : F,  a / b * c = a * c / b -/
lemma div_mul_eq_mul_div {F : Type u} [Field F] (a b c : F) :
    a / b * c = a * c / b := by
  sorry

/-- A factor of the numerator moves out behind the quotient.

  ∀ a b c : F,  a * b / c = a / c * b -/
lemma mul_div_right_comm {F : Type u} [Field F] (a b c : F) :
    a * b / c = a / c * b := by
  sorry

-- ## Division: moving a nonzero denominator across `=`

/-- A nonzero denominator on the left of `=` moves across as a factor.

  ∀ a b c : F,  b ≠ 0 → (a / b = c ↔ a = c * b) -/
lemma div_eq_iff {F : Type u} [Field F] {a b c : F}
    (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  sorry

/-- A nonzero denominator on the right of `=` moves across as a factor.

  ∀ a b c : F,  b ≠ 0 → (c = a / b ↔ c * b = a) -/
lemma eq_div_iff {F : Type u} [Field F] {a b c : F}
    (hb : b ≠ 0) : c = a / b ↔ c * b = a := by
  sorry

/-- One direction of `eq_div_iff`.

  ∀ a b c : F,  c ≠ 0 → a * c = b → a = b / c -/
lemma eq_div_of_mul_eq {F : Type u} [Field F] {a b c : F}
    (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  sorry

/-- One direction of `div_eq_iff`.

  ∀ a b c : F,  b ≠ 0 → a = c * b → a / b = c -/
lemma div_eq_of_eq_mul {F : Type u} [Field F] {a b c : F}
    (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  sorry

/-- A quotient by a nonzero element is one exactly when numerator and denominator are equal.

  ∀ a b : F,  b ≠ 0 → (a / b = 1 ↔ a = b) -/
lemma div_eq_one_iff_eq {F : Type u} [Field F] {a b : F}
    (hb : b ≠ 0) : a / b = 1 ↔ a = b := by
  sorry

/-- Two quotients with nonzero denominators are equal exactly when the cross products are.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → (a / b = c / d ↔ a * d = c * b) -/
lemma div_eq_div_iff {F : Type u} [Field F] {a b c d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b := by
  sorry

-- ## Division: sums of quotients

/-- Two quotients with nonzero denominators add over the product of the denominators.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → a / b + c / d = (a * d + b * c) / (b * d) -/
lemma div_add_div {F : Type u} [Field F] (a : F) {b : F} (c : F) {d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b + c / d = (a * d + b * c) / (b * d) := by
  sorry

/-- Two quotients with nonzero denominators subtract over the product of the denominators.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → a / b - c / d = (a * d - b * c) / (b * d) -/
lemma div_sub_div {F : Type u} [Field F] (a : F) {b : F} (c : F) {d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b - c / d = (a * d - b * c) / (b * d) := by
  sorry

/-- A sum that begins with the nonzero denominator splits off a one.

  ∀ a b : F,  b ≠ 0 → (b + a) / b = 1 + a / b -/
lemma same_add_div {F : Type u} [Field F] {a b : F}
    (h : b ≠ 0) : (b + a) / b = 1 + a / b := by
  sorry

/-- A difference that begins with the nonzero denominator splits off a one.

  ∀ a b : F,  b ≠ 0 → (b - a) / b = 1 - a / b -/
lemma same_sub_div {F : Type u} [Field F] {a b : F}
    (h : b ≠ 0) : (b - a) / b = 1 - a / b := by
  sorry

-- ## Inverses and quotients of nonzero elements
--
-- Mathlib states each of these with no hypothesis, because its field has
-- `0⁻¹ = 0`. A field here gives `0⁻¹` no value, so each asks that the
-- elements it inverts are nonzero. The names are Mathlib's.

/-- The inverse of the inverse of a nonzero element is the element.

  ∀ a : F,  a ≠ 0 → a⁻¹⁻¹ = a -/
lemma inv_inv {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  sorry

/-- The inverse of a product of nonzero elements is the product of the inverses.

  ∀ a b : F,  a ≠ 0 → b ≠ 0 → (a * b)⁻¹ = a⁻¹ * b⁻¹ -/
lemma mul_inv {F : Type u} [Field F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  sorry

/-- The inverse of the negation of a nonzero element is the negation of the inverse.

  ∀ a : F,  a ≠ 0 → (-a)⁻¹ = -a⁻¹ -/
lemma inv_neg {F : Type u} [Field F] {a : F}
    (ha : a ≠ 0) : (-a)⁻¹ = -a⁻¹ := by
  sorry

/-- The inverse of a quotient of nonzero elements is the quotient the other way up.

  ∀ a b : F,  a ≠ 0 → b ≠ 0 → (a / b)⁻¹ = b / a -/
lemma inv_div {F : Type u} [Field F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : (a / b)⁻¹ = b / a := by
  sorry

/-- A negation comes out of a nonzero denominator.

  ∀ a b : F,  b ≠ 0 → a / -b = -(a / b) -/
lemma div_neg {F : Type u} [Field F] (a : F) {b : F}
    (hb : b ≠ 0) : a / -b = -(a / b) := by
  sorry

/-- Dividing by two nonzero elements in turn is dividing by their product.

  ∀ a b c : F,  b ≠ 0 → c ≠ 0 → a / b / c = a / (b * c) -/
lemma div_div {F : Type u} [Field F] (a : F) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) : a / b / c = a / (b * c) := by
  sorry

/-- Dividing by a quotient of nonzero elements multiplies by its denominator.

  ∀ a b c : F,  b ≠ 0 → c ≠ 0 → a / (b / c) = a * c / b -/
lemma div_div_eq_mul_div {F : Type u} [Field F] (a : F) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) : a / (b / c) = a * c / b := by
  sorry

/-- Quotients with nonzero denominators multiply numerator by numerator and denominator by denominator.

  ∀ a b c d : F,  b ≠ 0 → d ≠ 0 → a / b * (c / d) = a * c / (b * d) -/
lemma div_mul_div_comm {F : Type u} [Field F] (a : F) {b : F} (c : F) {d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b * (c / d) = a * c / (b * d) := by
  sorry

/-- A nonzero factor in front of numerator and denominator cancels.

  ∀ a b c : F,  b ≠ 0 → c ≠ 0 → c * a / (c * b) = a / b -/
lemma mul_div_mul_left {F : Type u} [Field F] (a : F) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) : c * a / (c * b) = a / b := by
  sorry

/-- A nonzero factor behind numerator and denominator cancels.

  ∀ a b c : F,  b ≠ 0 → c ≠ 0 → a * c / (b * c) = a / b -/
lemma mul_div_mul_right {F : Type u} [Field F] (a : F) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) : a * c / (b * c) = a / b := by
  sorry

end Aim
