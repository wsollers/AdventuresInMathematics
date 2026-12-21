/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Bounds.Bounds
import Aim.OrderTheory.Bounds.Completeness
import Aim.SetTheory.Predicates
import Aim.Algebra.Theorems.OrderedField.AbsoluteValue.AbsoluteValue

/-!
# Suprema and infima on the real line

The names `IsSup` and `IsInf`, the supremum and the infimum by
approximation (Bartle 2.3.3), and the Completeness Property (Bartle 2.3.6).

The real line here is an ordered field `R`. A supremum is a hypothesis,
`IsSup S a`, and not a value, so a statement about a supremum that is given
needs no completeness.

The statements that say a supremum or an infimum exists are `exists_isSup`
and `exists_isInf`. They are over a complete ordered field,
`[CompleteOrderedField R]`. Until the real numbers are constructed, that
class is how the Completeness Property is assumed: Bartle and Sherbert,
*Introduction to Real Analysis*, 4th edition, 2.3.6, page 39, where it is
the book's last assumption about the real numbers.

In analysis the least upper bound is called the supremum and the greatest
lower bound the infimum. `IsSup` and `IsInf` are the names for them here.
They are abbreviations of `IsLUB` and `IsGLB`, so every lemma about `IsLUB`
applies to `IsSup` as it stands, and the lemmas keep `isLUB` in their names.

This file imports order theory and algebra. It imports nothing from
`Aim/Topology/` and nothing from `Aim/MetricSpaces/`.

The arithmetic of bounds and suprema is in `BoundsAlgebra.lean`, beside this
file.
-/

namespace Aim

universe u

-- ## Supremum and infimum

/-- `a` is the supremum of `S`: `a` is the least upper bound of `S`.

  IsSup S a  :⟺  IsLUB S a

The name used in analysis for `IsLUB`. In a proof, `rw [IsSup] at h` turns
`h : IsSup S a` into `h : IsLUB S a`. -/
abbrev IsSup {X : Type u} [SetModel X] [LE X]
  (S : Set X) (a : X) : Prop :=
  IsLUB S a

/-- `a` is the infimum of `S`: `a` is the greatest lower bound of `S`.

  IsInf S a  :⟺  IsGLB S a

The name used in analysis for `IsGLB`. In a proof, `rw [IsInf] at h` turns
`h : IsInf S a` into `h : IsGLB S a`. -/
abbrev IsInf {X : Type u} [SetModel X] [LE X]
  (S : Set X) (a : X) : Prop :=
  IsGLB S a

-- ## The supremum and the infimum by approximation (Bartle 2.3.3)
--
-- These two use only the order. They are stated here, under the names of
-- analysis, because the ε forms in `BoundsAlgebra.lean` are built on them.

/-- `a` is the supremum of `S` if and only if `a` is an upper bound of `S`
and every `b` less than `a` is exceeded by some element of `S`. Bartle,
Lemma 2.3.3, page 38.

  ∀ S : Set R, ∀ a : R,
    IsSup S a ↔ a ∈ upperBounds S ∧ ∀ b : R, b < a → ∃ x : R, x ∈ S ∧ b < x

The book states it for a nonempty `S`. That hypothesis is not used and is
left out. From left to right, the second half is `exists_mem_gt_of_lt_isLUB`
of order theory. -/
theorem isSup_iff_forall_lt_exists_mem_gt {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a : R} :
    IsSup S a ↔ a ∈ upperBounds S ∧ ∀ b : R, b < a → ∃ x : R, x ∈ S ∧ b < x := by
  sorry

/-- `a` is the infimum of `S` if and only if `a` is a lower bound of `S`
and every `b` greater than `a` exceeds some element of `S`. The statement
of Lemma 2.3.3 for the infimum; the book leaves it to the reader.

  ∀ S : Set R, ∀ a : R,
    IsInf S a ↔ a ∈ lowerBounds S ∧ ∀ b : R, a < b → ∃ x : R, x ∈ S ∧ x < b -/
theorem isInf_iff_forall_gt_exists_mem_lt {R : Type u} [SetModel R] [OrderedField R]
    {S : Set R} {a : R} :
    IsInf S a ↔ a ∈ lowerBounds S ∧ ∀ b : R, a < b → ∃ x : R, x ∈ S ∧ x < b := by
  sorry

-- ## The Completeness Property (Bartle 2.3.6)

/-- The Completeness Property, also called the Supremum Property: every
nonempty set that is bounded above has a supremum. Bartle 2.3.6.

  ∀ S : Set R,  S.Nonempty → BddAbove S → ∃ a : R, IsSup S a

In the book this is an assumption about the real numbers. Here it is the
assumption carried by `[CompleteOrderedField R]`: the field
`exists_isLeastUpperBound` of the class `IsOrderComplete`. -/
theorem exists_isSup {R : Type u} [SetModel R] [CompleteOrderedField R]
    {S : Set R} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ a : R, IsSup S a := by
  obtain ⟨b, hb⟩ := hbdd
  exact IsOrderComplete.exists_isLeastUpperBound S hne ⟨b, mem_upperBounds_iff.mp hb⟩

/-- Every nonempty set that is bounded below has an infimum. Bartle, the
paragraph after 2.3.6, where it is deduced from the Completeness Property.

  ∀ S : Set R,  S.Nonempty → BddBelow S → ∃ a : R, IsInf S a

The book reflects the set, `{-s : s ∈ S}`. In order theory it is already
proved another way, as `exists_isGLB`. -/
theorem exists_isInf {R : Type u} [SetModel R] [CompleteOrderedField R]
    {S : Set R} (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ a : R, IsInf S a := by
  exact exists_isGLB hne hbdd

end Aim
