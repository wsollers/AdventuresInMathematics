/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.PositiveCone
import Aim.Algebra.Structures.OrderedFieldPresentations
import Aim.Algebra.Theorems.OrderedRing
import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator

/-!
# The positive cone and the order it defines

Statements are ordered by dependency. Every one is proved.

The definitions are in `Structures/PositiveCone.lean`. The file has five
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

5. **The ordered field of a cone.** A field given with a positive cone,
   `OrderedFieldCone` of
   `Aim/Algebra/Structures/OrderedFieldPresentations.lean`, is an
   `OrderedField`. The certificate is assembled from the lemmas of part 3;
   no proof is added.

Parts 3 and 4 together say that the two bases agree: an order gives a cone,
a cone gives an order. One half of "each construction undoes the other" is
proved in part 4: the cone of an order gives the order back. The other
half, that the order of a cone gives the cone back, is not stated.

Throughout, `F` is a field, `P` is a set of elements of `F`, and `a`, `b`,
`c` are elements of `F`.
-/

namespace Aim

universe u

-- ## 1. Reading the definitions

/-- `a` is less than `b` in the order defined by `P` exactly when `b - a` is
in `P`. -/
lemma coneLT_iff {F : Type u} [SetModel F] [Field F]
    {P : Set F} {a b : F} :
    ConeLT P a b ↔ b - a ∈ P := by
  constructor
  . -- (⇒) unfold ConeLT
    intro hcone
    exact hcone
  . -- (⇐) b - a ∈ P is the definition of ConeLT
    intro hposDef
    exact hposDef

/-- `a` is at most `b` in the order defined by `P` exactly when `a` is less
than `b` or equal to it. -/
lemma coneLE_iff {F : Type u} [SetModel F] [Field F]
    {P : Set F} {a b : F} :
    ConeLE P a b ↔ ConeLT P a b ∨ a = b := by
  constructor
  . -- (⇒) unfold ConeLE
    intro hCone
    exact hCone
  . -- (⇐) the condition is the definition of ConeLE
    intro hDef
    exact hDef

/-- An element is in the set of positive elements exactly when it is greater
than zero. -/
lemma mem_positiveCone_iff {X : Type u} [SetModel X] [Zero X] [LT X]
    {x : X} :
    x ∈ positiveCone X ↔ 0 < x := by
  exact Set.mem_setOf_iff


-- ## 2. The cone alone

namespace IsPositiveCone

/-- Trichotomy: every element is exactly one of positive, zero, or the
negative of a positive element. -/
theorem trichotomy {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a : F) :
    (a ∈ P ∧ a ≠ 0 ∧ -a ∉ P) ∨ (a ∉ P ∧ a = 0 ∧ -a ∉ P) ∨ (a ∉ P ∧ a ≠ 0 ∧ -a ∈ P) := by
  have hzero_notMem := hP.zero_notMem
  have hneg_notMem := hP.neg_notMem a
  have hmem_or_neg_mem := hP.mem_or_neg_mem a
  by_cases ha0 : a = 0
  · right
    left
    refine ⟨?_, ha0, ?_⟩
    · intro haP
      rw [ha0] at haP
      exact hzero_notMem haP
    · intro hnaP
      rw [ha0, neg_zero] at hnaP
      exact hzero_notMem hnaP
  · rcases hmem_or_neg_mem ha0 with haP | hnaP
    · left
      exact ⟨haP, ha0, hneg_notMem haP⟩
    · right
      right
      refine ⟨?_, ha0, hnaP⟩
      intro haP
      exact hneg_notMem haP hnaP

/-- An element of a positive cone is not zero. -/
lemma ne_zero {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ∈ P) :
    a ≠ 0 := by
  intro ha0 --because negation we intro and get the negation and False as goal
  have hzero_notMem := hP.zero_notMem
  rw [ha0] at ha
  exact hzero_notMem ha

/-- The product of two negatives of positive elements is positive. -/
proposition mul_mem_of_neg_mem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (ha : -a ∈ P) (hb : -b ∈ P) :
    a * b ∈ P := by
  have hab := hP.mul_mem (-a) (-b)
  have hmul := hab ha hb      -- hmul : a * -b ∈ P
  rw [neg_mul_neg] at hmul
  exact hmul

/-- The product of a positive element and the negative of a positive element
is the negative of a positive element. -/
proposition neg_mul_mem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (ha : a ∈ P) (hb : -b ∈ P) :
    -(a * b) ∈ P := by
  have hab := hP.mul_mem a (-b)
  have hmul := hab ha hb      -- hmul : a * -b ∈ P
  rw [mul_neg] at hmul        -- hmul : -(a * b) ∈ P
  exact hmul

/-- The square of a nonzero element is positive. -/
proposition mul_self_mem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ≠ 0) :
    a * a ∈ P := by
  have hmem_or_neg_mem := hP.mem_or_neg_mem a
  have hcases := hmem_or_neg_mem ha
  rcases hcases with hpos | hneg
  . -- case a ∈ P: P is closed under products
    have hmul := hP.mul_mem a a
    have hmem := (hmul hpos) hpos
    exact hmem
  . -- case -a ∈ P: (-a) * (-a) = a * a
    have hmul := hP.mul_mem (-a) (-a)
    have hmem := (hmul hneg) hneg
    rw [neg_mul_neg] at hmem    -- hmem : a * a ∈ P
    exact hmem

/-- One is positive. -/
corollary one_mem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) :
    (1 : F) ∈ P := by
  have hmem_or_neg_mem := hP.mem_or_neg_mem (1 : F)
  have hdiff : (0 : F) ≠ 1 := IsZeroNeOne.zero_ne_one
  have hdiff := hdiff.symm
  have hor := hmem_or_neg_mem hdiff
  have hnoneg := hP.neg_notMem (-1)
  rcases hor with hone | hnegone
  · -- hone : 1 ∈ P
    exact hone
  · -- hnegone : -1 ∈ P
    have hprod := hP.mul_mem (-1) (-1) hnegone hnegone   -- hprod : -1 * -1 ∈ P
    rw [neg_mul, mul_neg, neg_neg, mul_one] at hprod     -- hprod : 1 ∈ P
    exact hprod


/-- Minus one is not positive. -/
corollary neg_one_notMem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) :
    -(1 : F) ∉ P := by
  intro hneg
  have hneg_notMem := hP.neg_notMem (-1 : F)
  have hcontra := hneg_notMem hneg
  rw [neg_neg] at hcontra
  exact hcontra hP.one_mem


/-- The inverse of a positive element is positive. -/
proposition inv_mem {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a : F} (ha : a ∈ P) :
    a⁻¹ ∈ P := by
  have ha0 : a ≠ 0 := hP.ne_zero ha
  have hinv0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hor := hP.mem_or_neg_mem a⁻¹ hinv0
  rcases hor with hpos | hneg
  · exact hpos
  · have hprod := hP.neg_mul_mem ha hneg                -- hprod : -(a * a⁻¹) ∈ P
    rw [IsMulInvCancel.mul_inv_cancel a ha0] at hprod   -- hprod : -1 ∈ P
    exact absurd hprod hP.neg_one_notMem

end IsPositiveCone

-- ## 3. The order defined by a cone

/-- The elements greater than zero in the order defined by `P` are the
elements of `P`. This holds for any set `P`. -/
lemma coneLT_zero_iff {F : Type u} [SetModel F] [Field F]
    {P : Set F} {a : F} :
    ConeLT P 0 a ↔ a ∈ P := by
  constructor
  . -- (⇒) simplify a - 0 to a
    intro hltCone
    rw [ConeLT] at hltCone
    rw [sub_eq_add_neg] at hltCone
    rw [neg_zero] at hltCone
    rw [add_zero] at hltCone
    exact hltCone
  . -- (⇐) simplify a - 0 to a
    intro ha
    rw [ConeLT]
    rw [sub_eq_add_neg]
    rw [neg_zero]
    rw [add_zero]
    exact ha

/-- The set of elements greater than zero in the order defined by `P` is `P`. -/
corollary setOf_coneLT_zero {F : Type u} [SetModel F] [Field F]
    (P : Set F) :
    {x | ConeLT P 0 x} = P := by
  apply Set.ext
  intro x
  rw [Set.mem_setOf_iff]
  exact coneLT_zero_iff

/-- No element is less than itself. -/
proposition coneLT_irrefl {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a : F) :
    ¬ ConeLT P a a := by
  intro haa
  rw [coneLT_iff, sub_self] at haa
  exact hP.zero_notMem haa

/-- The strict order is transitive. -/
proposition coneLT_trans {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b c : F}
    (hab : ConeLT P a b) (hbc : ConeLT P b c) :
    ConeLT P a c := by
  rw [coneLT_iff] at hab hbc ⊢
  have hsum := hP.add_mem (b - a) (c - b) hab hbc
  have heq : (b - a) + (c - b) = c - a := by
    calc
      (b - a) + (c - b) = (b + -a) + (c + -b) := by rw [sub_eq_add_neg, sub_eq_add_neg]
      _ = (c + -b) + (b + -a)                 := IsAddComm.add_comm _ _
      _ = c + (-b + (b + -a))                 := IsAddAssoc.add_assoc _ _ _
      _ = c + ((-b + b) + -a)                 := by rw [← IsAddAssoc.add_assoc (-b) b (-a)]
      _ = c + (0 + -a)                        := by rw [neg_add_cancel]
      _ = c + -a                              := by rw [IsZeroAdd.zero_add]
      _ = c - a                               := (sub_eq_add_neg c a).symm
  rw [heq] at hsum
  exact hsum

/-- If `a` is less than `b` then `b` is not less than `a`. -/
corollary coneLT_asymm {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} (hab : ConeLT P a b) :
    ¬ ConeLT P b a := by
  intro hba
  exact coneLT_irrefl hP a (coneLT_trans hP hab hba)

/-- Trichotomy of the order: of any two elements, one is less than the other
or they are equal. -/
theorem coneLT_trichotomy {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a b : F) :
    ConeLT P a b ∨ a = b ∨ ConeLT P b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hdiff : b - a ≠ 0 := by
      intro hzero
      exact hab ((sub_eq_zero b a).mp hzero).symm
    rcases hP.mem_or_neg_mem (b - a) hdiff with hpos | hneg
    · left
      exact (coneLT_iff).mpr hpos
    · right
      right
      rw [neg_sub] at hneg
      exact (coneLT_iff).mpr hneg

/-- Every element is at most itself. This holds for any set `P`. -/
lemma coneLE_refl {F : Type u} [SetModel F] [Field F]
    (P : Set F) (a : F) :
    ConeLE P a a := by
  rw [coneLE_iff]
  exact Or.inr rfl

/-- The order is transitive. -/
proposition coneLE_trans {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b c : F}
    (hab : ConeLE P a b) (hbc : ConeLE P b c) :
    ConeLE P a c := by
  rw [coneLE_iff] at hab hbc ⊢
  rcases hab with hab_lt | rfl
  · rcases hbc with hbc_lt | rfl
    · exact Or.inl (coneLT_trans hP hab_lt hbc_lt)
    · exact Or.inl hab_lt
  · exact hbc

/-- The order is antisymmetric. -/
proposition coneLE_antisymm {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F}
    (hab : ConeLE P a b) (hba : ConeLE P b a) :
    a = b := by
  rw [coneLE_iff] at hab hba
  rcases hab with hab_lt | hab_eq
  · rcases hba with hba_lt | hba_eq
    · exact False.elim (coneLT_asymm hP hab_lt hba_lt)
    · exact hba_eq.symm
  · exact hab_eq

/-- The order is total. -/
proposition coneLE_total {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) (a b : F) :
    ConeLE P a b ∨ ConeLE P b a := by
  rcases coneLT_trichotomy hP a b with hab_lt | hab_eq | hba_lt
  · left
    rw [coneLE_iff]
    exact Or.inl hab_lt
  · left
    rw [coneLE_iff]
    exact Or.inr hab_eq
  · right
    rw [coneLE_iff]
    exact Or.inl hba_lt

/-- The strict order is the order without its reverse. -/
proposition coneLT_iff_coneLE_not_coneLE {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F} :
    ConeLT P a b ↔ ConeLE P a b ∧ ¬ ConeLE P b a := by
  constructor
  · intro hab
    refine ⟨(coneLE_iff).mpr (Or.inl hab), ?_⟩
    intro hba
    rw [coneLE_iff] at hba
    rcases hba with hba_lt | hba_eq
    · exact coneLT_asymm hP hab hba_lt
    · rw [hba_eq] at hab
      exact coneLT_irrefl hP a hab
  · rintro ⟨hab_le, hnba_le⟩
    rw [coneLE_iff] at hab_le
    rcases hab_le with hab_lt | hab_eq
    · exact hab_lt
    · exfalso
      apply hnba_le
      rw [hab_eq]
      exact coneLE_refl P b

/-- Adding the same element on the right preserves the order. This holds for
any set `P`. -/
proposition coneLE_add_right {F : Type u} [SetModel F] [Field F]
    {P : Set F} {a b : F} (hab : ConeLE P a b) (c : F) :
    ConeLE P (a + c) (b + c) := by
  rw [coneLE_iff] at hab ⊢
  rcases hab with hab_lt | rfl
  · left
    rw [coneLT_iff] at hab_lt ⊢
    have heq : (b + c) - (a + c) = b - a := by
      calc
        (b + c) - (a + c) = (b + c) + -(a + c) := sub_eq_add_neg _ _
        _ = (b + c) + (-c + -a)                := by rw [neg_add_rev]
        _ = ((b + c) + -c) + -a                := (IsAddAssoc.add_assoc _ _ _).symm
        _ = (b + (c + -c)) + -a                := by rw [IsAddAssoc.add_assoc b c (-c)]
        _ = (b + 0) + -a                       := by rw [IsAddNegCancel.add_neg_cancel]
        _ = b + -a                             := by rw [add_zero]
        _ = b - a                              := (sub_eq_add_neg b a).symm
    rw [heq]
    exact hab_lt
  · right
    rfl

/-- The product of two elements greater than zero is greater than zero. -/
proposition coneLT_mul_pos {F : Type u} [SetModel F] [Field F]
    {P : Set F} (hP : IsPositiveCone P) {a b : F}
    (ha : ConeLT P 0 a) (hb : ConeLT P 0 b) :
    ConeLT P 0 (a * b) := by
  rw [coneLT_zero_iff] at ha hb ⊢
  exact hP.mul_mem a b ha hb

-- ## 4. The cone of an ordered field

/-- The positive elements of an ordered field form a positive cone. -/
theorem isPositiveCone_positiveCone (F : Type u) [SetModel F] [OrderedField F] :
    IsPositiveCone (positiveCone F) := by
  refine
    { add_mem := fun a b ha hb => ?_
      mul_mem := fun a b ha hb => ?_
      zero_notMem := ?_
      neg_notMem := fun a ha hna => ?_
      mem_or_neg_mem := fun a ha0 => ?_ }
  · rw [mem_positiveCone_iff] at ha hb ⊢
    exact add_pos ha hb
  · rw [mem_positiveCone_iff] at ha hb ⊢
    exact IsMulPos.mul_pos a b ha hb
  · rw [mem_positiveCone_iff]
    exact lt_irrefl (0 : F)
  · rw [mem_positiveCone_iff] at ha hna
    have hneg : -a < 0 := neg_lt_zero.mpr ha
    exact lt_asymm hna hneg
  · rw [mem_positiveCone_iff, mem_positiveCone_iff]
    rcases lt_trichotomy a 0 with hlt | heq | hgt
    · right
      exact neg_pos.mpr hlt
    · exact False.elim (ha0 heq)
    · left
      exact hgt

/-- The strict order defined by the positive elements of an ordered field is
the strict order of the field. -/
theorem coneLT_positiveCone_iff {F : Type u} [SetModel F] [OrderedField F]
    {a b : F} :
    ConeLT (positiveCone F) a b ↔ a < b := by
  rw [coneLT_iff, mem_positiveCone_iff]
  constructor
  · intro hpos
    have hlt := add_lt_add_left hpos a
    rw [IsZeroAdd.zero_add, sub_eq_add_neg, IsAddAssoc.add_assoc, neg_add_cancel, add_zero] at hlt
    exact hlt
  · intro hab
    have hlt := add_lt_add_left hab (-a)
    rw [IsAddNegCancel.add_neg_cancel, ← sub_eq_add_neg] at hlt
    exact hlt

/-- The order defined by the positive elements of an ordered field is the
order of the field. -/
theorem coneLE_positiveCone_iff {F : Type u} [SetModel F] [OrderedField F]
    {a b : F} :
    ConeLE (positiveCone F) a b ↔ a ≤ b := by
  rw [coneLE_iff, coneLT_positiveCone_iff, le_iff_lt_or_eq]

-- ## 5. The ordered field of a cone

/-- The order of an ordered field given by its positive elements: `<` is
`ConeLT` and `≤` is `ConeLE`, for the cone of the field. Each law is a lemma
of part 3. Deciding `a ≤ b` uses classical logic, so the order is
`noncomputable`. -/
noncomputable instance OrderedFieldCone.toLinearOrder {F : Type u} [SetModel F]
    [OrderedFieldCone F] : LinearOrder F :=
    { le := ConeLE (OrderedFieldCone.cone (F := F))
      lt := ConeLT (OrderedFieldCone.cone (F := F))
      le_refl := coneLE_refl OrderedFieldCone.cone
      le_trans := fun _ _ _ a_le_b b_le_c =>
          coneLE_trans OrderedFieldCone.isPositiveCone a_le_b b_le_c
      lt_iff_le_not_le := fun _ _ =>
          coneLT_iff_coneLE_not_coneLE OrderedFieldCone.isPositiveCone
      le_antisymm := fun _ _ a_le_b b_le_a =>
          coneLE_antisymm OrderedFieldCone.isPositiveCone a_le_b b_le_a
      le_total := coneLE_total OrderedFieldCone.isPositiveCone
      decLE := fun _ _ => Classical.propDecidable _ }

/-- In an ordered field given by its positive elements, adding an element
preserves `≤`. `coneLE_add_right` is the proof. -/
instance OrderedFieldCone.toIsAddLEAddLeft {F : Type u} [SetModel F]
    [OrderedFieldCone F] : IsAddLEAddLeft F :=
    ⟨fun _ _ a_le_b c => coneLE_add_right a_le_b c⟩

/-- In an ordered field given by its positive elements, a product of
positive elements is positive. `coneLT_mul_pos` is the proof. -/
instance OrderedFieldCone.toIsMulPos {F : Type u} [SetModel F]
    [OrderedFieldCone F] : IsMulPos F :=
    ⟨fun _ _ a_pos b_pos =>
        coneLT_mul_pos OrderedFieldCone.isPositiveCone a_pos b_pos⟩

/-- An ordered field given by its positive elements is an ordered field. No
law is written here: the order is the instance above, and the laws of a
strictly ordered ring are found from `IsAddLEAddLeft` and `IsMulPos`. -/
noncomputable instance OrderedFieldCone.toOrderedField {F : Type u} [SetModel F]
    [OrderedFieldCone F] : OrderedField F :=
    { }

end Aim
