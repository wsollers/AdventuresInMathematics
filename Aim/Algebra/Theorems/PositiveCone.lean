/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.PositiveCone
import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator

/-!
# The positive cone and the order it defines

Statements are exercises for the learner, ordered by dependency. Every proof
is `sorry`.

The definitions are in `Structures/PositiveCone.lean`. The file has four
parts.

1. **Reading the definitions.** One lemma for each definition. Later proofs
   cite these and do not unfold the definitions.
2. **The cone alone.** What follows from the laws of a positive cone in a
   field.
3. **The order defined by a cone.** Each axiom of an ordered field, for the
   relations `ConeLT P` and `ConeLE P`.
4. **The cone of an ordered field.** The positive elements of an ordered
   field form a positive cone, and the order they define is the order the
   field started with.

Parts 3 and 4 together say that the two bases agree: an order gives a cone,
a cone gives an order, and each construction undoes the other.

Throughout, `F` is a field, `P` is a set of elements of `F`, and `a`, `b`,
`c` are elements of `F`.
-/

namespace Aim

universe u

-- ## 1. Reading the definitions

/-- `a` is less than `b` in the order defined by `P` exactly when `b - a` is
in `P`. -/
lemma coneLT_iff {F : Type u} [Field F]
    {P : Set F} {a b : F} :
    ConeLT P a b ↔ b - a ∈ P := by
  sorry

/-- `a` is at most `b` in the order defined by `P` exactly when `a` is less
than `b` or equal to it. -/
lemma coneLE_iff {F : Type u} [Field F]
    {P : Set F} {a b : F} :
    ConeLE P a b ↔ ConeLT P a b ∨ a = b := by
  sorry

/-- An element is in the set of positive elements exactly when it is greater
than zero. -/
lemma mem_positiveCone_iff {X : Type u} [Zero X] [LT X]
    {x : X} :
    x ∈ positiveCone X ↔ 0 < x := by
  sorry

-- ## 2. The cone alone

namespace IsPositiveCone

/-- Trichotomy: every element is exactly one of positive, zero, or the
negative of a positive element. -/
theorem trichotomy {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a : F) :
    (a ∈ P ∧ a ≠ 0 ∧ -a ∉ P) ∨ (a ∉ P ∧ a = 0 ∧ -a ∉ P) ∨ (a ∉ P ∧ a ≠ 0 ∧ -a ∈ P) := by
  sorry

/-- An element of a positive cone is not zero. -/
lemma ne_zero {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ∈ P) :
    a ≠ 0 := by
  sorry

/-- The product of two negatives of positive elements is positive. -/
proposition mul_mem_of_neg_mem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (ha : -a ∈ P) (hb : -b ∈ P) :
    a * b ∈ P := by
  sorry

/-- The product of a positive element and the negative of a positive element
is the negative of a positive element. -/
proposition neg_mul_mem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (ha : a ∈ P) (hb : -b ∈ P) :
    -(a * b) ∈ P := by
  sorry

/-- The square of a nonzero element is positive. -/
proposition mul_self_mem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ≠ 0) :
    a * a ∈ P := by
  sorry

/-- One is positive. -/
corollary one_mem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) :
    (1 : F) ∈ P := by
  sorry

/-- Minus one is not positive. -/
corollary neg_one_notMem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) :
    -(1 : F) ∉ P := by
  sorry

/-- The inverse of a positive element is positive. -/
proposition inv_mem {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ∈ P) :
    a⁻¹ ∈ P := by
  sorry

end IsPositiveCone

-- ## 3. The order defined by a cone

/-- The elements greater than zero in the order defined by `P` are the
elements of `P`. This holds for any set `P`. -/
lemma coneLT_zero_iff {F : Type u} [Field F]
    {P : Set F} {a : F} :
    ConeLT P 0 a ↔ a ∈ P := by
  sorry

/-- The set of elements greater than zero in the order defined by `P` is `P`. -/
corollary setOf_coneLT_zero {F : Type u} [Field F]
    (P : Set F) :
    {x | ConeLT P 0 x} = P := by
  sorry

/-- No element is less than itself. -/
proposition coneLT_irrefl {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a : F) :
    ¬ ConeLT P a a := by
  sorry

/-- The strict order is transitive. -/
proposition coneLT_trans {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b c : F}
    (hab : ConeLT P a b) (hbc : ConeLT P b c) :
    ConeLT P a c := by
  sorry

/-- If `a` is less than `b` then `b` is not less than `a`. -/
corollary coneLT_asymm {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (hab : ConeLT P a b) :
    ¬ ConeLT P b a := by
  sorry

/-- Trichotomy of the order: of any two elements, one is less than the other
or they are equal. -/
theorem coneLT_trichotomy {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a b : F) :
    ConeLT P a b ∨ a = b ∨ ConeLT P b a := by
  sorry

/-- Every element is at most itself. This holds for any set `P`. -/
lemma coneLE_refl {F : Type u} [Field F]
    (P : Set F) (a : F) :
    ConeLE P a a := by
  sorry

/-- The order is transitive. -/
proposition coneLE_trans {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b c : F}
    (hab : ConeLE P a b) (hbc : ConeLE P b c) :
    ConeLE P a c := by
  sorry

/-- The order is antisymmetric. -/
proposition coneLE_antisymm {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F}
    (hab : ConeLE P a b) (hba : ConeLE P b a) :
    a = b := by
  sorry

/-- The order is total. -/
proposition coneLE_total {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a b : F) :
    ConeLE P a b ∨ ConeLE P b a := by
  sorry

/-- The strict order is the order without its reverse. -/
proposition coneLT_iff_coneLE_not_coneLE {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} :
    ConeLT P a b ↔ ConeLE P a b ∧ ¬ ConeLE P b a := by
  sorry

/-- Adding the same element on the right preserves the order. This holds for
any set `P`. -/
proposition coneLE_add_right {F : Type u} [Field F]
    {P : Set F} {a b : F} (hab : ConeLE P a b) (c : F) :
    ConeLE P (a + c) (b + c) := by
  sorry

/-- The product of two elements greater than zero is greater than zero. -/
proposition coneLT_mul_pos {F : Type u} [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F}
    (ha : ConeLT P 0 a) (hb : ConeLT P 0 b) :
    ConeLT P 0 (a * b) := by
  sorry

-- ## 4. The cone of an ordered field

/-- The positive elements of an ordered field form a positive cone. -/
theorem isPositiveCone_positiveCone (F : Type u) [OrderedField F] :
    IsPositiveCone (positiveCone F) := by
  sorry

/-- The strict order defined by the positive elements of an ordered field is
the strict order of the field. -/
theorem coneLT_positiveCone_iff {F : Type u} [OrderedField F]
    {a b : F} :
    ConeLT (positiveCone F) a b ↔ a < b := by
  sorry

/-- The order defined by the positive elements of an ordered field is the
order of the field. -/
theorem coneLE_positiveCone_iff {F : Type u} [OrderedField F]
    {a b : F} :
    ConeLE (positiveCone F) a b ↔ a ≤ b := by
  sorry

end Aim
