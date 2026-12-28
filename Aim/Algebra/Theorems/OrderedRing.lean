/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Arithmetic.Multiplication.Signs

/-!
# A strictly ordered ring from the law of a textbook

A textbook's ordered field has two laws that join the order to the
operations:

    a ≤ b → a + c ≤ b + c          0 < a → 0 < b → 0 < a * b

`IsStrictOrderedRing` (`Aim/Algebra/Structures/Ordered.lean`) asks for the
first, and for two others in place of the second:

    0 ≤ 1          0 < a → b < c → a * b < a * c

Each of the two is derived here from the textbook's law, and the instance
follows. So a construction that has proved the textbook's two laws is a
strictly ordered ring, and `instance : OrderedField Q := { }` compiles for
it.

| Law of the ring | Derivation | From |
|---|---|---|
| `0 ≤ 1` | `zero_le_one_of_mul_pos` | positive products, `0 ≠ 1`, a linear order |
| `0 < a → b < c → a * b < a * c` | `mul_lt_mul_of_pos_left_of_mul_pos` | positive products, with `c - b` |

Each proof is a copy of the proof of the lemma of the same name without
`_of_mul_pos`, in `Aim/Algebra/Arithmetic/Multiplication/`. Those lemmas
ask for a strictly ordered ring, so they cannot prove that something is
one.

The other direction is `mul_pos_of_mul_lt_mul_of_pos_left`, in
`Aim/Algebra/Theorems/Ordered.lean`.
-/

namespace Aim

universe u

/-- Multiplication by a positive left factor preserves `<`, derived from
the law that a product of positive elements is positive.

  ∀ a b c : R,  a < b → 0 < c → c * a < c * b -/
proposition mul_lt_mul_of_pos_left_of_mul_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] {a b c : R}
    (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  -- `a < b` says that the difference `b - a` is positive.
  have hdiff : 0 < b - a := sub_pos.mpr hab
  -- The axiom: the product of two positive elements is positive.
  have hprod := IsMulPos.mul_pos c (b - a) hc hdiff
  -- Distribute `c` over the difference: `0 < c * b - c * a`.
  rw [mul_sub] at hprod
  -- A positive difference says the order again.
  exact sub_pos.mp hprod

/-- One is nonnegative, derived from the law that a product of positive
elements is positive.

  0 ≤ 1 -/
lemma zero_le_one_of_mul_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsZeroNeOne R] [IsMulPos R] :
    (0 : R) ≤ 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : R)
  rw [IsOneMul.one_mul] at h1sq
  have hcontra := le_of_lt hcontra
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : R) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm

/-- A commutative ring with a linear order, the two laws of a textbook and
`0 ≠ 1` is a strictly ordered ring. `zero_le_one_of_mul_pos` and
`mul_lt_mul_of_pos_left_of_mul_pos` are the proofs. -/
instance {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [IsZeroNeOne R]
    [IsMulPos R] : IsStrictOrderedRing R :=
  { zero_le_one := zero_le_one_of_mul_pos
    mul_lt_mul_of_pos_left := fun _ a_pos _ _ b_lt_c =>
      mul_lt_mul_of_pos_left_of_mul_pos b_lt_c a_pos }

end Aim
