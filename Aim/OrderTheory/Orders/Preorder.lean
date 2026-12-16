/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.OrderRelations

/-!
# Preorders

A preorder bundles a non-strict comparison with reflexivity and transitivity.
Distinct elements may be below each other; antisymmetry belongs to PartialOrder.
Strict comparison is the asymmetric part: `a < b` means `a ≤ b` and not `b ≤ a`.
In particular, it is not generally equivalent to `a ≤ b` and `a ≠ b`.
-/

namespace Aim

universe u

/-- A reflexive and transitive comparison with its linked strict comparison. -/
class Preorder (X : Type u)
    extends LE X, LT X, IsLERefl X, IsLETrans X, IsLTIffLENotLE X

-- Strict and mixed comparisons

/-- No element is strictly less than itself. -/
lemma lt_irrefl {F : Type u} [Preorder F] (a : F) : ¬ a < a := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  intro h
  exact h.2 h.1

/-- A strict inequality implies the corresponding non-strict inequality. -/
lemma le_of_lt {F : Type u} [Preorder F] {a b : F} (h : a < b) : a ≤ b := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at h
  exact h.1

/-- Strict inequality implies that the elements are unequal. -/
lemma ne_of_lt {F : Type u} [Preorder F] {a b : F} (h : a < b) : a ≠ b := by
  intro hne
  rw [hne] at h
  exact (lt_irrefl b) h

/-- A strict inequality rules out the reverse non-strict inequality. -/
lemma not_le_of_gt {F : Type u} [Preorder F] {a b : F} (h : a < b) : ¬ b ≤ a := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at h
  exact h.2

/-- A non-strict inequality rules out the reverse strict inequality. -/
lemma not_lt_of_ge {F : Type u} [Preorder F] {a b : F} (h : a ≤ b) : ¬ b < a := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  intro hneg
  have hba := hneg.1
  have hnab : ¬(a <= b) := hneg.2
  exact hnab h

/-- Strict order is asymmetric. -/
lemma lt_asymm {F : Type u} [Preorder F] {a b : F} (h : a < b) : ¬ b < a := by
  intro hba
  have hnle : ¬ b ≤ a := not_le_of_gt h
  have hle : b ≤ a   := le_of_lt hba
  exact hnle hle

/-- Strict order is transitive. -/
proposition lt_trans {F : Type u} [Preorder F] {a b c : F}
  (hab : a < b) (hbc : b < c) : a < c := by
  have hab_le := le_of_lt hab
  have hbc_le := le_of_lt hbc
  have hac : a ≤ c := IsLETrans.le_trans a b c hab_le hbc_le
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  constructor
  . -- a ≤ c, by transitivity
    exact hac
  . -- ¬ c ≤ a: otherwise b ≤ a
    rw [IsLTIffLENotLE.lt_iff_le_not_le] at hab
    rw [IsLTIffLENotLE.lt_iff_le_not_le] at hbc
    intro hca
    have hba : b ≤ a := IsLETrans.le_trans b c a hbc_le hca
    exact hab.2 hba

/-- A strict inequality followed by a non-strict one remains strict. -/
lemma lt_of_lt_of_le {F : Type u} [Preorder F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hab_le := le_of_lt hab
  have hac : a ≤ c := IsLETrans.le_trans a b c hab_le hbc
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  constructor
  . -- a ≤ c, by transitivity
    exact hac
  . -- ¬ c ≤ a: otherwise b ≤ a
    intro hca
    have hba : b ≤ a := IsLETrans.le_trans b c a hbc hca
    rw [IsLTIffLENotLE.lt_iff_le_not_le] at hab
    exact hab.2 hba

/-- A non-strict inequality followed by a strict one remains strict. -/
lemma lt_of_le_of_lt {F : Type u} [Preorder F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  constructor
  . -- a ≤ c, by transitivity
    have hbc_le := le_of_lt hbc
    have hac : a ≤ c := IsLETrans.le_trans a b c hab hbc_le
    exact hac
  . -- ¬ c ≤ a: otherwise c ≤ b
    intro hca
    have hcb : c ≤ b := IsLETrans.le_trans c a b hca hab
    rw [IsLTIffLENotLE.lt_iff_le_not_le] at hbc
    exact hbc.2 hcb

-- ## More ways to build and to read a comparison
--
-- Statements to prove. Throughout, `F` is a preorder and `a`, `b`, `c` are
-- elements of `F`.

/-- A strict inequality, read from the larger side, makes the elements unequal.

  ∀ a b : F,  b < a → a ≠ b -/
lemma ne_of_gt {F : Type u} [Preorder F] {a b : F} (h : b < a) : a ≠ b := by
  exact (ne_of_lt h).symm

/-- Equal elements are comparable.

  ∀ a b : F,  a = b → a ≤ b -/
lemma le_of_eq {F : Type u} [Preorder F] {a b : F} (h : a = b) : a ≤ b := by
  subst b
  exact le_refl a

/-- An element that is strictly less than or equal to another is at most it.

  ∀ a b : F,  a < b ∨ a = b → a ≤ b -/
lemma le_of_lt_or_eq {F : Type u} [Preorder F] {a b : F}
    (h : a < b ∨ a = b) : a ≤ b := by
  rcases h with hlt | rfl
  · exact le_of_lt hlt
  · exact le_refl a

/-- The two halves of the definition of `<` give a strict inequality. This
builds `a < b` without unfolding the definition.

  ∀ a b : F,  a ≤ b → ¬ b ≤ a → a < b -/
lemma lt_of_le_not_ge {F : Type u} [Preorder F] {a b : F}
    (hab : a ≤ b) (hba : ¬ b ≤ a) : a < b := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  exact ⟨hab, hba⟩

/-- A strict inequality followed by an equality.

  ∀ a b c : F,  a < b → b = c → a < c -/
lemma lt_of_lt_of_eq {F : Type u} [LT F] {a b c : F}
    (hab : a < b) (hbc : b = c) : a < c := by
  exact hbc ▸ hab

/-- An equality followed by a strict inequality.

  ∀ a b c : F,  a = b → b < c → a < c -/
lemma lt_of_eq_of_lt {F : Type u} [LT F] {a b c : F}
    (hab : a = b) (hbc : b < c) : a < c := by
  exact hab.symm ▸ hbc

-- ## Bridges to core Lean: chains with `calc` that contain `<`
--
-- `calc` joins two steps of a chain with an instance of core Lean's `Trans`
-- class. The instance for `≤` followed by `≤` is in `OrderRelations.lean`.
-- These three cover the chains in which a step is strict; the result is
-- strict as soon as one step is.
--
--   calc a ≤ b := hab
--     _ < c := hbc        -- the chain proves a < c

/-- A step `a < b` followed by a step `b < c` gives `a < c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· < ·) (· < ·) (· < ·) :=
  ⟨lt_trans⟩

/-- A step `a < b` followed by a step `b ≤ c` gives `a < c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· < ·) (· ≤ ·) (· < ·) :=
  ⟨lt_of_lt_of_le⟩

/-- A step `a ≤ b` followed by a step `b < c` gives `a < c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· ≤ ·) (· < ·) (· < ·) :=
  ⟨lt_of_le_of_lt⟩

-- The same three for a descending chain. `a > b` is notation for `b < a`,
-- so each is the lemma above with the two steps in the other order. The
-- instance for `≥` followed by `≥` is in `OrderRelations.lean`.
--
--   calc a ≥ b := hab
--     _ > c := hbc        -- the chain proves a > c

/-- A step `a > b` followed by a step `b > c` gives `a > c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· > ·) (· > ·) (· > ·) :=
  ⟨fun hab hbc => lt_trans hbc hab⟩

/-- A step `a > b` followed by a step `b ≥ c` gives `a > c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· > ·) (· ≥ ·) (· > ·) :=
  ⟨fun hab hbc => lt_of_le_of_lt hbc hab⟩

/-- A step `a ≥ b` followed by a step `b > c` gives `a > c`. For `calc`. -/
instance {F : Type u} [Preorder F] :
    Trans (α := F) (· ≥ ·) (· > ·) (· > ·) :=
  ⟨fun hab hbc => lt_of_lt_of_le hbc hab⟩

-- 1. Relation Refinement (Two preorders on the same carrier type `P`)
/-- `B` dominates/refines `A` as a preorder relation on `P`: every comparison in `A` holds in `B`. -/
def PreorderDominates {P : Type u} (A B : Preorder P) : Prop :=
  ∀ x y : P, A.le x y → B.le x y

/-- Compatibility name with the same comparison direction as PreorderDominates. -/
def PreorderMinorizes {P : Type u} (A B : Preorder P) : Prop :=
  ∀ x y : P, A.le x y → B.le x y

end Aim
