/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Subtraction.Order
import Aim.Algebra.Arithmetic.Division.Field
import Aim.Algebra.Theorems.Ordered

/-!
# Multiplication and order

Each statement asks for a strictly ordered commutative ring,

    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

so the integers will have them, and an ordered field has them because it is
one. No proof uses an inverse for `*`. Until 27 December 2026 each asked for
an ordered field.

The proofs cite `IsMulPos.mul_pos`: a product of positive elements is
positive. A strictly ordered ring has that law through
`mul_pos_of_mul_lt_mul_of_pos_left`, in `Aim/Algebra/Theorems/Ordered.lean`,
which is an open exercise. Until it is proved, `#print axioms` on a lemma of
this file shows `sorryAx`.

Two lemmas ask for less, `[IsOrderedAddMonoid R] [IsMulPos R]` in place of
`[IsStrictOrderedRing R]`: `mul_lt_mul_of_pos_right` and
`mul_lt_mul_of_neg_right`. The derivation of `0 ≤ 1` from positive products
(`Aim/Algebra/Theorems/OrderedRing.lean`) cites them, so they cannot ask for
the structure it proves. They do not rest on the open exercise.
-/

namespace Aim

universe u

-- ## Order with multiplication

/-- The product of two nonnegative elements is nonnegative. -/
lemma mul_nonneg {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : (0 : R) = a
  . rw [← ha0, zero_mul]
    exact le_refl (0 : R)
  . by_cases hb0 : (0 : R) = b
    . rw [← hb0, mul_zero]
      exact le_refl (0 : R)
    . have hapos : 0 < a := lt_of_le_of_ne 0 a ha ha0
      have hbpos : 0 < b := lt_of_le_of_ne 0 b hb hb0
      exact le_of_lt (IsMulPos.mul_pos a b hapos hbpos)

/-- Multiplication by a positive right factor preserves `<`. -/
proposition mul_lt_mul_of_pos_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] {a b c : R}
    (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hprod := IsMulPos.mul_pos (b - a) c hdiff hc
  rw [sub_mul] at hprod
  exact sub_pos.mp hprod

/-- Multiplication by a positive left factor preserves `<`. -/
proposition mul_lt_mul_of_pos_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  -- `a < b` says that the difference `b - a` is positive.
  have hdiff : 0 < b - a := sub_pos.mpr hab
  -- The axiom: the product of two positive elements is positive.
  have hprod := IsMulPos.mul_pos c (b - a) hc hdiff
  -- Distribute `c` over the difference: `0 < c * b - c * a`.
  rw [mul_sub] at hprod
  -- A positive difference says the order again.
  exact sub_pos.mp hprod

/-- Multiplication by a nonnegative right factor preserves `≤`. -/
proposition mul_le_mul_of_nonneg_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  have hprod := mul_nonneg hdiff hc
  rw [sub_mul] at hprod
  exact sub_nonneg.mp hprod

/-- Multiplication by a nonnegative left factor preserves `≤`. -/
proposition mul_le_mul_of_nonneg_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  have hprod := mul_nonneg hc hdiff
  rw [mul_sub] at hprod
  exact sub_nonneg.mp hprod

/-- Multiplication by a negative right factor reverses `<`. -/
proposition mul_lt_mul_of_neg_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] {a b c : R}
    (hab : a < b) (hc : c < 0) : b * c < a * c := by
  have hnegc := neg_pos_of_neg hc
  have hmul := mul_lt_mul_of_pos_right hab hnegc
  rw [mul_neg, mul_neg] at hmul
  have hrev := neg_lt_neg hmul
  rw [neg_neg, neg_neg] at hrev
  exact hrev

/-- Multiplication by a negative left factor reverses `<`. -/
proposition mul_lt_mul_of_neg_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a < b) (hc : c < 0) : c * b < c * a := by
  have hmul := mul_lt_mul_of_neg_right hab hc
  rw [IsMulComm.mul_comm b c, IsMulComm.mul_comm a c] at hmul
  exact hmul

/-- Multiplication by a nonpositive right factor reverses `≤`. -/
proposition mul_le_mul_of_nonpos_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  have hnegc : 0 ≤ -c := by aim_sub_order
  have hmul := mul_le_mul_of_nonneg_right hab hnegc
  rw [mul_neg, mul_neg] at hmul
  exact (show -(a * c) ≤ -(b * c) ↔ b * c ≤ a * c by aim_sub_order).mp hmul

/-- Multiplication by a nonpositive left factor reverses `≤`. -/
proposition mul_le_mul_of_nonpos_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hab : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have hnegc : 0 ≤ -c := by aim_sub_order
  have hmul := mul_le_mul_of_nonneg_left hab hnegc
  rw [neg_mul, neg_mul] at hmul
  exact (neg_le_neg_iff (c * a) (c * b)).mp hmul

-- ## Multiplying two inequalities, and cancelling a factor
--
-- Throughout, `F` is an ordered field and `a`, `b`, `c`, `d` are elements
-- of `F`.

/-- Multiplying a strict inequality by a non-strict one. The two sign
hypotheses are on the factors that stay fixed in each step.

  ∀ a b c d : R,  a < b → c ≤ d → 0 < c → 0 ≤ b → a * c < b * d -/
lemma mul_lt_mul {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c d : R}
    (hab : a < b) (hcd : c ≤ d) (hc : 0 < c) (hb : 0 ≤ b) : a * c < b * d := by
  have hmul1 := mul_lt_mul_of_pos_right hab hc
  have hmul2 := mul_le_mul_of_nonneg_left hcd hb
  exact lt_of_lt_of_le hmul1 hmul2

/-- Multiplying a non-strict inequality by a strict one.

  ∀ a b c d : R,  a ≤ b → c < d → 0 ≤ c → 0 < b → a * c < b * d -/
lemma mul_lt_mul' {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c d : R}
    (hab : a ≤ b) (hcd : c < d) (hc : 0 ≤ c) (hb : 0 < b) : a * c < b * d := by
  have hmul1 := mul_le_mul_of_nonneg_right hab hc
  have hmul2 := mul_lt_mul_of_pos_left hcd hb
  exact lt_of_le_of_lt hmul1 hmul2

/-- A nonnegative left factor can be cancelled from `<`.

  ∀ a b c : R,  a * b < a * c → 0 ≤ a → b < c -/
lemma lt_of_mul_lt_mul_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (h : a * b < a * c) (ha : 0 ≤ a) : b < c := by
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact hbc
  · rw [hbc] at h
    exact False.elim (lt_irrefl _ h)
  · have hmul : a * c ≤ a * b :=
      mul_le_mul_of_nonneg_left (le_of_lt hcb) ha
    exact False.elim (lt_irrefl _ (lt_of_lt_of_le h hmul))

/-- A nonnegative right factor can be cancelled from `<`.

  ∀ a b c : R,  b * a < c * a → 0 ≤ a → b < c -/
lemma lt_of_mul_lt_mul_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (h : b * a < c * a) (ha : 0 ≤ a) : b < c := by
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact hbc
  · rw [hbc] at h
    exact False.elim (lt_irrefl _ h)
  · have hmul : c * a ≤ b * a :=
      mul_le_mul_of_nonneg_right (le_of_lt hcb) ha
    exact False.elim (lt_irrefl _ (lt_of_lt_of_le h hmul))

/-- A positive left factor can be cancelled from `<`, both ways.

  ∀ a b c : R,  0 < a → (a * b < a * c ↔ b < c) -/
lemma mul_lt_mul_iff_of_pos_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (ha : 0 < a) : a * b < a * c ↔ b < c := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left h (le_of_lt ha)
  · intro h
    exact mul_lt_mul_of_pos_left h ha

/-- A positive right factor can be cancelled from `<`, both ways.

  ∀ a b c : R,  0 < a → (b * a < c * a ↔ b < c) -/
lemma mul_lt_mul_iff_of_pos_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (ha : 0 < a) : b * a < c * a ↔ b < c := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_right h (le_of_lt ha)
  · intro h
    exact mul_lt_mul_of_pos_right h ha

-- ## Multiplication and `≤`: the remaining forms

/-- Two inequalities multiply when the two factors that are used as multipliers are nonnegative.

  ∀ a b c d : R,  a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d -/
lemma mul_le_mul {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c d : R}
    (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d := by
  calc
    a * c ≤ b * c := mul_le_mul_of_nonneg_right hab hc
    _ ≤ b * d := mul_le_mul_of_nonneg_left hcd hb

/-- A positive factor on the left cancels from both sides of `≤`.

  ∀ a b c : R,  0 < a → (a * b ≤ a * c ↔ b ≤ c) -/
lemma mul_le_mul_iff_of_pos_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (ha : 0 < a) : a * b ≤ a * c ↔ b ≤ c := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hcb
    exact not_lt_of_ge h (mul_lt_mul_of_pos_left hcb ha)
  · intro hbc
    exact mul_le_mul_of_nonneg_left hbc (le_of_lt ha)

/-- A negative factor on the left cancels from both sides of `≤` and reverses it.

  ∀ a b c : R,  c < 0 → (c * a ≤ c * b ↔ b ≤ a) -/
lemma mul_le_mul_left_of_neg {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hc : c < 0) : c * a ≤ c * b ↔ b ≤ a := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hab
    exact not_lt_of_ge h (mul_lt_mul_of_neg_left hab hc)
  · intro hba
    exact mul_le_mul_of_nonpos_left hba (le_of_lt hc)

/-- A negative factor on the left cancels from both sides of `<` and reverses it.

  ∀ a b c : R,  c < 0 → (c * a < c * b ↔ b < a) -/
lemma mul_lt_mul_left_of_neg {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (hc : c < 0) : c * a < c * b ↔ b < a := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro hab
    exact not_le_of_gt h (mul_le_mul_of_nonpos_left hab (le_of_lt hc))
  · intro hba
    exact mul_lt_mul_of_neg_left hba hc

/-- A positive factor on the left cancels from `≤`.

  ∀ a b c : R,  a * b ≤ a * c → 0 < a → b ≤ c -/
lemma le_of_mul_le_mul_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (h : a * b ≤ a * c) (ha : 0 < a) : b ≤ c := by
  exact (mul_le_mul_iff_of_pos_left ha).mp h

/-- A positive factor on the right cancels from `≤`.

  ∀ a b c : R,  b * a ≤ c * a → 0 < a → b ≤ c -/
lemma le_of_mul_le_mul_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b c : R}
    (h : b * a ≤ c * a) (ha : 0 < a) : b ≤ c := by
  rw [IsMulComm.mul_comm b a, IsMulComm.mul_comm c a] at h
  exact le_of_mul_le_mul_left h ha

end Aim
