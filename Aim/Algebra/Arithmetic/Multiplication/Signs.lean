/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Multiplication.Order

/-!
# Signs and squares

The sign of a product, squares, and the sign of `1`.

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

Three lemmas ask for less, `[IsOrderedAddMonoid R] [IsMulPos R]` in place of
`[IsStrictOrderedRing R]`: `mul_pos_of_neg_of_neg`, `mul_self_pos` and
`mul_self_nonneg`. The derivation of `0 ≤ 1` from positive products
(`Aim/Algebra/Theorems/OrderedRing.lean`) cites them, so they cannot ask for
the structure it proves. They do not rest on the open exercise.
-/

namespace Aim

universe u

-- ## The sign of a product
--
-- The axiom `mul_pos` is the case of two positive factors. These are the
-- other three cases.

/-- The product of two negative elements is positive.

  ∀ a b : R,  a < 0 → b < 0 → 0 < a * b -/
lemma mul_pos_of_neg_of_neg {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] {a b : R}
    (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have hlt := mul_lt_mul_of_neg_right  ha hb
  rw [zero_mul] at hlt
  exact hlt

/-- A positive element times a negative one is negative.

  ∀ a b : R,  0 < a → b < 0 → a * b < 0 -/
lemma mul_neg_of_pos_of_neg {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hlt := mul_lt_mul_of_neg_right ha hb
  rw [zero_mul] at hlt
  exact hlt

/-- A negative element times a positive one is negative.

  ∀ a b : R,  a < 0 → 0 < b → a * b < 0 -/
lemma mul_neg_of_neg_of_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : a < (0 : R)) (hb : (0 : R) < b) : a * b < (0 : R) := by
  have h := mul_lt_mul_of_pos_left ha hb
  rw [mul_zero] at h
  rw [IsMulComm.mul_comm]
  exact h

-- ## Squares and one
--
-- The squares come first: `1` is the square `1 * 1`, so `zero_lt_one` can
-- use `mul_self_pos`.

/-- The square of a nonzero element is strictly positive. -/
lemma mul_self_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] {a : R}
    (ha : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  . -- hpos : 0 < a
    have hans := (IsMulPos.mul_pos a a hpos) hpos
    exact hans
  . -- hpos : ¬ (0 < a)
    push_neg at hpos
    have hneg : a < 0 := lt_of_le_of_ne a 0 hpos ha
    have hans := mul_pos_of_neg_of_neg hneg hneg
    exact hans

/-- The square of any element is nonnegative. -/
lemma mul_self_nonneg {R : Type u}
    [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R] (a : R) :
    (0 : R) ≤ a * a := by
  by_cases ha : a = (0 : R)
  . rw [ha, mul_zero]
    exact le_refl (0 : R)
  . exact le_of_lt (mul_self_pos ha)

/-- One is strictly positive. -/
lemma zero_lt_one {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : (0 : R) < 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : R)
  rw [IsOneMul.one_mul] at h1sq
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : R) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm


/-- One is nonnegative. -/
lemma zero_le_one {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : (0 : R) ≤ 1 := by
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

/-- One is strictly positive. The same statement as `zero_lt_one`, under
the second name Mathlib gives it.

  0 < 1 -/
corollary one_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : (0 : R) < 1 := by
  apply Classical.byContradiction
  intro hcontra
  push_neg at hcontra
  have h1sq := mul_self_nonneg (1 : R)
  rw [IsOneMul.one_mul] at h1sq
  have hcases := lt_or_eq_of_le hcontra
  have hq := le_antisymm hcontra h1sq
  have hne : (0 : R) ≠ 1 := by
    exact IsZeroNeOne.zero_ne_one
  exact hne hq.symm

/-- Every element is strictly below its successor.

  ∀ a : R,  a < a + 1 -/
lemma lt_add_one {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a : R) : a < a + 1 := by
  exact lt_add_of_pos_right a zero_lt_one

-- ## The sign of a product, both ways

/-- A product is positive exactly when the factors have the same strict sign.

  ∀ a b : R,  0 < a * b ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) -/
lemma mul_pos_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R} :
    0 < a * b ↔ 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := by
  constructor
  · intro hprod
    have h : a * 0 < a * b := by
      rw [mul_zero]
      exact hprod
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    · exact Or.inr ⟨hneg, (mul_lt_mul_left_of_neg hneg).mp h⟩
    · rw [hzero, zero_mul] at hprod
      exact False.elim (lt_irrefl 0 hprod)
    · exact Or.inl ⟨hpos, (mul_lt_mul_iff_of_pos_left hpos).mp h⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact IsMulPos.mul_pos a b ha hb
    · exact mul_pos_of_neg_of_neg ha hb

/-- A product is negative exactly when the factors have opposite strict signs.

  ∀ a b : R,  a * b < 0 ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) -/
lemma mul_neg_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R} :
    a * b < 0 ↔ 0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b := by
  constructor
  . -- (⇒) Compare the product with a * 0.
    intro hprod
    have hlt : a * b < a * 0 := by
      rw [mul_zero]
      exact hprod
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    . -- A negative multiplier reverses the comparison.
      exact Or.inr ⟨hneg, (mul_lt_mul_left_of_neg hneg).mp hlt⟩
    . -- A zero factor would give 0 < 0.
      rw [hzero, zero_mul] at hprod
      exact False.elim (lt_irrefl 0 hprod)
    . -- A positive multiplier preserves the comparison.
      exact Or.inl ⟨hpos, (mul_lt_mul_iff_of_pos_left hpos).mp hlt⟩
  . -- (⇐) Opposite signs give a negative product.
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    . exact mul_neg_of_pos_of_neg ha hb
    . exact mul_neg_of_neg_of_pos ha hb

-- ## The sign of a product, with `≤`

/-- A nonnegative element times a nonpositive one is nonpositive.

  ∀ a b : R,  0 ≤ a → b ≤ 0 → a * b ≤ 0 -/
lemma mul_nonpos_of_nonneg_of_nonpos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have hprod := mul_le_mul_of_nonneg_left hb ha
  rw [mul_zero] at hprod
  exact hprod

/-- A nonpositive element times a nonnegative one is nonpositive.

  ∀ a b : R,  a ≤ 0 → 0 ≤ b → a * b ≤ 0 -/
lemma mul_nonpos_of_nonpos_of_nonneg {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have hprod := mul_le_mul_of_nonneg_right ha hb
  rw [zero_mul] at hprod
  exact hprod

/-- The product of two nonpositive elements is nonnegative.

  ∀ a b : R,  a ≤ 0 → b ≤ 0 → 0 ≤ a * b -/
lemma mul_nonneg_of_nonpos_of_nonpos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have hprod := mul_le_mul_of_nonpos_left hb ha
  rw [mul_zero] at hprod
  exact hprod

/-- A product is nonnegative exactly when both factors are nonnegative or both are nonpositive.

  ∀ a b : R,  0 ≤ a * b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 -/
lemma mul_nonneg_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R} :
    0 ≤ a * b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 := by
  constructor
  . -- (⇒) The sign of a determines how to cancel it.
    intro hprod
    have hle : a * 0 ≤ a * b := by
      rw [mul_zero]
      exact hprod
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    . -- A negative factor reverses the inequality.
      have hb := (mul_le_mul_left_of_neg hneg).mp hle
      exact Or.inr ⟨le_of_lt hneg, hb⟩
    . -- When a is zero, either sign of b is possible.
      subst a
      rcases le_total 0 b with hb | hb
      . exact Or.inl ⟨le_refl 0, hb⟩
      . exact Or.inr ⟨le_refl 0, hb⟩
    . -- A positive factor preserves the inequality.
      have hb := (mul_le_mul_iff_of_pos_left hpos).mp hle
      exact Or.inl ⟨le_of_lt hpos, hb⟩
  . -- (⇐) Apply the product rule for the given signs.
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    . exact mul_nonneg ha hb
    . exact mul_nonneg_of_nonpos_of_nonpos ha hb

/-- A product is nonpositive exactly when one factor is nonnegative and the other is nonpositive.

  ∀ a b : R,  a * b ≤ 0 ↔ 0 ≤ a ∧ b ≤ 0 ∨ a ≤ 0 ∧ 0 ≤ b -/
lemma mul_nonpos_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R} :
    a * b ≤ 0 ↔ 0 ≤ a ∧ b ≤ 0 ∨ a ≤ 0 ∧ 0 ≤ b := by
  constructor
  . -- (⇒) The sign of a determines how to cancel it.
    intro hprod
    have hle : a * b ≤ a * 0 := by
      rw [mul_zero]
      exact hprod
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    . -- A negative factor reverses the inequality.
      have hb := (mul_le_mul_left_of_neg hneg).mp hle
      exact Or.inr ⟨le_of_lt hneg, hb⟩
    . -- When a is zero, either sign of b is possible.
      subst a
      rcases le_total b 0 with hb | hb
      . exact Or.inl ⟨le_refl 0, hb⟩
      . exact Or.inr ⟨le_refl 0, hb⟩
    . -- A positive factor preserves the inequality.
      have hb := (mul_le_mul_iff_of_pos_left hpos).mp hle
      exact Or.inl ⟨le_of_lt hpos, hb⟩
  . -- (⇐) Apply the product rule for the given signs.
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    . exact mul_nonpos_of_nonneg_of_nonpos ha hb
    . exact mul_nonpos_of_nonpos_of_nonneg ha hb

/-- The factors of a positive product are both positive or both negative.

  ∀ a b : R,  0 < a * b → 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 -/
lemma pos_and_pos_or_neg_and_neg_of_mul_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (h : 0 < a * b) : 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := by
  exact mul_pos_iff.mp h

/-- In a positive product, one factor is positive exactly when the other is.

  ∀ a b : R,  0 < a * b → (0 < a ↔ 0 < b) -/
lemma pos_iff_pos_of_mul_pos {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (h : 0 < a * b) : 0 < a ↔ 0 < b := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  . -- Both factors are positive.
    exact ⟨fun _ => hb, fun _ => ha⟩
  . -- Both factors are negative, so either positive hypothesis is impossible.
    constructor
    . intro hpos
      exact False.elim (lt_asymm ha hpos)
    . intro hpos
      exact False.elim (lt_asymm hb hpos)

-- ## Squares and order

/-- Squaring keeps `≤` between nonnegative elements.

  ∀ a b : R,  0 ≤ a → a ≤ b → a * a ≤ b * b -/
lemma mul_self_le_mul_self {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := le_trans ha hab
  exact mul_le_mul hab hab ha hb

/-- Squaring keeps `<` between nonnegative elements.

  ∀ a b : R,  0 ≤ a → a < b → a * a < b * b -/
lemma mul_self_lt_mul_self {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  exact mul_lt_mul' (le_of_lt hab) hab ha hb

/-- Nonnegative elements are in the same order as their squares, for `≤`.

  ∀ a b : R,  0 ≤ a → 0 ≤ b → (a ≤ b ↔ a * a ≤ b * b) -/
lemma mul_self_le_mul_self_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a * a ≤ b * b := by
  constructor
  . -- (⇒) Squaring preserves the order of nonnegative elements.
    intro hab
    exact mul_self_le_mul_self ha hab
  . -- (⇐) A strict inequality in reverse would reverse the squares.
    intro hsq
    apply le_of_not_gt
    intro hba
    have hlt := mul_self_lt_mul_self hb hba
    exact not_lt_of_ge hsq hlt

/-- Nonnegative elements are in the same order as their squares, for `<`.

  ∀ a b : R,  0 ≤ a → 0 ≤ b → (a < b ↔ a * a < b * b) -/
lemma mul_self_lt_mul_self_iff {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a * a < b * b := by
  constructor
  . -- (⇒) Squaring preserves strict order on nonnegative elements.
    intro hab
    exact mul_self_lt_mul_self ha hab
  . -- (⇐) If b ≤ a, its square would also be at most the square of a.
    intro hsq
    apply lt_of_not_ge
    intro hba
    have hle := mul_self_le_mul_self hb hba
    exact not_le_of_gt hsq hle

-- ## Multiplying by an element compared with one

/-- A nonnegative element does not go below when multiplied on the right by an element at least one.

  ∀ a b : R,  0 ≤ a → 1 ≤ b → a ≤ a * b -/
lemma le_mul_of_one_le_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  have hprod := mul_le_mul_of_nonneg_left hb ha
  rw [IsMulOne.mul_one] at hprod
  exact hprod

/-- A nonnegative element does not go below when multiplied on the left by an element at least one.

  ∀ a b : R,  0 ≤ b → 1 ≤ a → b ≤ a * b -/
lemma le_mul_of_one_le_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (hb : 0 ≤ b) (ha : 1 ≤ a) : b ≤ a * b := by
  have hprod := mul_le_mul_of_nonneg_right ha hb
  rw [IsOneMul.one_mul] at hprod
  exact hprod

/-- A nonnegative element does not go above when multiplied on the right by an element at most one.

  ∀ a b : R,  0 ≤ a → b ≤ 1 → a * b ≤ a -/
lemma mul_le_of_le_one_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 ≤ a) (hb : b ≤ 1) : a * b ≤ a := by
  have hprod := mul_le_mul_of_nonneg_left hb ha
  rw [IsMulOne.mul_one] at hprod
  exact hprod

/-- A nonnegative element does not go above when multiplied on the left by an element at most one.

  ∀ a b : R,  0 ≤ b → a ≤ 1 → a * b ≤ b -/
lemma mul_le_of_le_one_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (hb : 0 ≤ b) (ha : a ≤ 1) : a * b ≤ b := by
  have hprod := mul_le_mul_of_nonneg_right ha hb
  rw [IsOneMul.one_mul] at hprod
  exact hprod

/-- A positive element goes strictly above when multiplied on the right by an element above one.

  ∀ a b : R,  0 < a → 1 < b → a < a * b -/
lemma lt_mul_of_one_lt_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 < a) (hb : 1 < b) : a < a * b := by
  have hprod := mul_lt_mul_of_pos_left hb ha
  rw [IsMulOne.mul_one] at hprod
  exact hprod

/-- A positive element goes strictly above when multiplied on the left by an element above one.

  ∀ a b : R,  0 < b → 1 < a → b < a * b -/
lemma lt_mul_of_one_lt_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (hb : 0 < b) (ha : 1 < a) : b < a * b := by
  have hprod := mul_lt_mul_of_pos_right ha hb
  rw [IsOneMul.one_mul] at hprod
  exact hprod

/-- A positive element goes strictly below when multiplied on the right by an element below one.

  ∀ a b : R,  0 < a → b < 1 → a * b < a -/
lemma mul_lt_of_lt_one_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 0 < a) (hb : b < 1) : a * b < a := by
  have hprod := mul_lt_mul_of_pos_left hb ha
  rw [IsMulOne.mul_one] at hprod
  exact hprod

/-- A positive element goes strictly below when multiplied on the left by an element below one.

  ∀ a b : R,  0 < b → a < 1 → a * b < b -/
lemma mul_lt_of_lt_one_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (hb : 0 < b) (ha : a < 1) : a * b < b := by
  have hprod := mul_lt_mul_of_pos_right ha hb
  rw [IsOneMul.one_mul] at hprod
  exact hprod

-- ## A product compared with one

/-- The product of two elements at least one is at least one.

  ∀ a b : R,  1 ≤ a → 1 ≤ b → 1 ≤ a * b -/
lemma one_le_mul_of_one_le_of_one_le {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have ha₀ : 0 ≤ a := le_trans zero_le_one ha
  have hprod := le_mul_of_one_le_right ha₀ hb
  exact le_trans ha hprod

/-- The product of an element at most one and an element between zero and one is at most one.

  ∀ a b : R,  a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 -/
lemma mul_le_one₀ {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  have hprod := mul_le_of_le_one_left hb₀ ha
  exact le_trans hprod hb

/-- An element at least one times an element above one is above one.

  ∀ a b : R,  1 ≤ a → 1 < b → 1 < a * b -/
lemma one_lt_mul_of_le_of_lt {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 1 ≤ a) (hb : 1 < b) : 1 < a * b := by
  have hpos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hprod := lt_mul_of_one_lt_right hpos hb
  exact lt_of_le_of_lt ha hprod

/-- An element above one times an element at least one is above one.

  ∀ a b : R,  1 < a → 1 ≤ b → 1 < a * b -/
lemma one_lt_mul_of_lt_of_le {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : 1 < a) (hb : 1 ≤ b) : 1 < a * b := by
  have hpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hprod := lt_mul_of_one_lt_left hpos ha
  exact lt_of_le_of_lt hb hprod

/-- A nonnegative element below one times an element at most one is below one.

  ∀ a b : R,  0 ≤ a → a < 1 → b ≤ 1 → a * b < 1 -/
lemma mul_lt_one_of_nonneg_of_lt_one_left {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 := by
  have hprod := mul_le_of_le_one_right ha₀ hb
  exact lt_of_le_of_lt hprod ha

/-- An element at most one times a nonnegative element below one is below one.

  ∀ a b : R,  a ≤ 1 → 0 ≤ b → b < 1 → a * b < 1 -/
lemma mul_lt_one_of_nonneg_of_lt_one_right {R : Type u}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 := by
  have hprod := mul_le_of_le_one_left hb₀ ha
  exact lt_of_le_of_lt hprod hb

end Aim
