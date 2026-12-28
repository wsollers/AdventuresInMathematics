/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Basic
import Aim.Algebra.Structures.Ring

/-!
# Multiplication with negation and subtraction

The lemmas of a commutative ring that join `*` to `-x` and to `a - b`. Each
asks for `[CommRing R]`.

| Statements | State |
|---|---|
| `neg_mul`, `mul_neg`, `neg_mul_neg`, `mul_sub`, `sub_mul` | proved |
| `neg_one_mul`, `mul_neg_one`, `neg_eq_neg_one_mul`, `neg_one_mul_neg`, `neg_mul_eq_neg_mul`, `neg_mul_eq_mul_neg`, `neg_mul_comm` | open |

Until 27 December 2026 these were stated for a field, in
`Aim/Algebra/Theorems/Field.lean`. No proof uses an inverse for `*`. The
proofs written use commutativity of `*`, so the ring is commutative; Mathlib
states them for a ring that need not be.
-/

namespace Aim

universe u

/-- A negated left factor negates the product. -/
lemma neg_mul {R : Type u} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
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
lemma mul_neg {R : Type u} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [IsMulComm.mul_comm]
  nth_rewrite 2 [IsMulComm.mul_comm]
  rw [neg_mul b a]

/-- The product of two negatives is the product of the originals. -/
proposition neg_mul_neg {R : Type u} [CommRing R] (a b : R) :
    (-a) * (-b) = a * b := by
  rw [neg_mul]
  rw [mul_neg]
  rw [neg_neg]

/-- Multiplication distributes over subtraction on the right. -/
lemma mul_sub {R : Type u} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg b c]
  rw [IsMulAdd.mul_add]
  rw [mul_neg]
  rw [sub_eq_add_neg (a * b) (a * c)]

/-- Multiplication distributes over subtraction on the left. -/
lemma sub_mul {R : Type u} [CommRing R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [IsMulComm.mul_comm]
  nth_rewrite 2 [IsMulComm.mul_comm]
  nth_rewrite 3 [IsMulComm.mul_comm]
  rw [mul_sub  c a b]

-- ## Negation and multiplication: the remaining identities

/-- Multiplying by minus one on the left negates.

  ∀ a : R,  (-1) * a = -a -/
lemma neg_one_mul {R : Type u} [CommRing R] (a : R) :
    (-1) * a = -a := by
  sorry

/-- Multiplying by minus one on the right negates.

  ∀ a : R,  a * (-1) = -a -/
lemma mul_neg_one {R : Type u} [CommRing R] (a : R) :
    a * (-1) = -a := by
  sorry

/-- A negation is a product with minus one.

  ∀ a : R,  -a = (-1) * a -/
lemma neg_eq_neg_one_mul {R : Type u} [CommRing R] (a : R) :
    -a = (-1) * a := by
  sorry

/-- Minus one times a negation is the element. Zorich, *Mathematical
Analysis I*, §2.1.2 c.4°.

  ∀ a : R,  (-1) * (-a) = a -/
lemma neg_one_mul_neg {R : Type u} [CommRing R] (a : R) :
    (-1) * (-a) = a := by
    sorry

/-- The negation of a product is the product with the first factor negated.

  ∀ a b : R,  -(a * b) = (-a) * b -/
lemma neg_mul_eq_neg_mul {R : Type u} [CommRing R] (a b : R) :
    -(a * b) = (-a) * b := by
  sorry

/-- The negation of a product is the product with the second factor negated.

  ∀ a b : R,  -(a * b) = a * (-b) -/
lemma neg_mul_eq_mul_neg {R : Type u} [CommRing R] (a b : R) :
    -(a * b) = a * (-b) := by
  sorry

/-- A negation moves from one factor to the other.

  ∀ a b : R,  (-a) * b = a * (-b) -/
lemma neg_mul_comm {R : Type u} [CommRing R] (a b : R) :
    (-a) * b = a * (-b) := by
  sorry

end Aim
