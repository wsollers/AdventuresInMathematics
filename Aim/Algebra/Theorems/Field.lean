/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field
import Aim.Algebra.Structures.Group
import Aim.Algebra.Theorems.Operation

/-!
# Lemmas about fields

The lemmas that assume a whole field. Those that need only some of the laws
are in `Theorems/Operation.lean`.

This file also declares that a field is an abelian group under `+`, so a
statement made for `[AddCommGroup X]` applies to a field.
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

-- ## A field is an abelian group under `+`

/-- A field is an abelian group under `+`. No law is written here. Four are
axioms of `Field`: associativity, commutativity, the identity on the left
and the inverse on the right. The identity on the right and the inverse on
the left are instances proved from those in `Theorems/Operation.lean`. The
`+`, the `0` and the `-a` of the group are the field's own. -/
instance {F : Type u} [Field F] : AddCommGroup F :=
  { }

-- ## Zero, negation and distributivity

/-- Multiplication by zero gives zero. -/
proposition mul_zero {F : Type u} [Field F] (a : F) : a * 0 = 0 := by
  have hdist := IsMulAdd.mul_add a (0 : F) 0
  have hdist := hdist.symm
  rw [IsZeroAdd.zero_add] at hdist
  have heq := congrArg (fun x => -(a * 0) + x) hdist
  rw [← IsAddAssoc.add_assoc] at heq
  rw [neg_add (a * 0)] at heq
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

/-- A negated left factor negates the product. -/
lemma neg_mul {F : Type u} [Field F] (a b : F) : (-a) * b = -(a * b) := by
  have h : b * 0 = 0 := mul_zero b
  nth_rewrite 1 [← IsAddNeg.add_neg a] at h
  rw [IsMulAdd.mul_add] at h
  have heq := congrArg (fun x => -(b * a) + x) h
  rw [← IsAddAssoc.add_assoc] at heq
  rw [add_zero] at heq
  rw [neg_add (b * a)] at heq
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

end Aim
