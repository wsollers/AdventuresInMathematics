import Aim.Relations.Relation.Interface.Properties
import Aim.Relations.Graph.Interface.FunctionGraph
import Aim.Relations.Relation.Theorems.Relation

/-!
# Algebraic tests and implications for relation properties

Givant, *Introduction to Relation Algebras*, §1.4, pp. 13–14.
The product R | S follows R first, so it is written `S.comp R` here.
-/

namespace Aim
namespace Relation

universe u v

variable {X : Type u} [SetModel (X × X)] {R S : Relation X X}

section Elementary

theorem symmetric_iff_inverse_subset :
    R.Symmetric ↔ R.inverse ⊆ R := by
    sorry

/-- Bourbaki's definition of a symmetric graph: it equals its inverse.
*Theory of Sets*, II, §3, no. 2, p. 78. -/
theorem symmetric_iff_inverse_eq :
    R.Symmetric ↔ R.inverse = R := by
    sorry

theorem asymmetric_iff_inter_inverse_eq_empty :
    R.Asymmetric ↔ R ∩ R.inverse = ∅ := by
    sorry

theorem transitive_iff_comp_subset :
    R.Transitive ↔ R.comp R ⊆ R := by
    sorry

theorem rightEuclidean_iff_comp_inverse_subset :
    R.RightEuclidean ↔ R.comp R.inverse ⊆ R := by
    sorry

theorem leftEuclidean_iff_inverse_comp_subset :
    R.LeftEuclidean ↔ R.inverse.comp R ⊆ R := by
    sorry

variable [SetModel X] {A : Set X}

/-- The inverse of `A ×ˢ B` is `B ×ˢ A`, so a product is symmetric exactly
when exchanging its factors gives the same set. In particular `A ×ˢ A` is
symmetric. -/
theorem symmetric_prod_iff (A B : Set X) :
    Symmetric (A ×ˢ B) ↔ A ×ˢ B = B ×ˢ A := by
    sorry

theorem reflexiveOn_iff_id_subset :
    R.ReflexiveOn A ↔ id A ⊆ R := by
    sorry

theorem irreflexive_iff_inter_id_eq_empty (h : R ⊆ A ×ˢ A) :
    R.Irreflexive ↔ R ∩ id A = ∅ := by
    sorry

theorem antisymmetric_iff_inter_inverse_subset_id (h : R ⊆ A ×ˢ A) :
    R.Antisymmetric ↔ R ∩ R.inverse ⊆ id A := by
    sorry

theorem connectedOn_iff_off_diagonal_subset :
    R.ConnectedOn A ↔ (A ×ˢ A) \ id A ⊆ R ∪ R.inverse := by
    sorry

theorem connexOn_iff_prod_subset :
    R.ConnexOn A ↔ A ×ˢ A ⊆ R ∪ R.inverse := by
    sorry

end Elementary

section Combinations

variable [SetModel X] {A : Set X}

theorem isToleranceOn_iff_union_subset (h : R ⊆ A ×ˢ A) :
    R.IsToleranceOn A ↔ id A ∪ R.inverse ⊆ R := by
    sorry

theorem isPartialEquivalenceOn_iff_union_subset (h : R ⊆ A ×ˢ A) :
    R.IsPartialEquivalenceOn A ↔ R.inverse ∪ R.comp R ⊆ R := by
    sorry

/-- Givant, Exercise 1.13. No reflexivity assumption on A is needed. -/
theorem symmetric_and_transitive_iff_inverse_comp_eq :
    R.Symmetric ∧ R.Transitive ↔ R.inverse.comp R = R := by
    sorry

theorem isEquivalenceOn_iff_union_subset (h : R ⊆ A ×ˢ A) :
    R.IsEquivalenceOn A ↔ id A ∪ R.inverse ∪ R.comp R ⊆ R := by
    sorry

/-- Givant's single equation for an equivalence, using R | R⁻¹. -/
theorem isEquivalenceOn_iff_id_union_inverse_comp_eq (h : R ⊆ A ×ˢ A) :
    R.IsEquivalenceOn A ↔ id A ∪ R.inverse.comp R = R := by
    sorry

theorem isPreorderOn_iff_union_subset (h : R ⊆ A ×ˢ A) :
    R.IsPreorderOn A ↔ id A ∪ R.comp R ⊆ R := by
    sorry

/-- Givant's two differences record violations of the partial order laws. -/
theorem isPartialOrderOn_iff_union_diff_eq_empty (h : R ⊆ A ×ˢ A) :
    R.IsPartialOrderOn A ↔ ((id A ∪ R.comp R) \ R) ∪ ((R ∩ R.inverse) \ id A) = ∅ := by
    sorry

theorem isStrictPartialOrderOn_iff_algebraic (h : R ⊆ A ×ˢ A) :
    R.IsStrictPartialOrderOn A ↔ R ∩ id A = ∅ ∧ R.comp R ⊆ R := by
    sorry

theorem isTotalPreorderOn_iff_algebraic (h : R ⊆ A ×ˢ A) :
    R.IsTotalPreorderOn A ↔ R.comp R ⊆ R ∧ R ∪ R.inverse = A ×ˢ A := by
    sorry

theorem isTotalOrderOn_iff_algebraic (h : R ⊆ A ×ˢ A) :
    R.IsTotalOrderOn A ↔
        R.comp R ⊆ R ∧ R ∪ R.inverse = A ×ˢ A ∧ R ∩ R.inverse ⊆ id A := by
    sorry

theorem isStrictTotalOrderOn_iff_algebraic (h : R ⊆ A ×ˢ A) :
    R.IsStrictTotalOrderOn A ↔ R.comp R ⊆ R ∧ R ∪ R.inverse = (A ×ˢ A) \ id A := by
    sorry

end Combinations

section Connections

theorem asymmetric_iff_irreflexive_and_antisymmetric :
    R.Asymmetric ↔ R.Irreflexive ∧ R.Antisymmetric := by
    sorry

theorem asymmetric_of_irreflexive_of_transitive (hi : R.Irreflexive) (ht : R.Transitive) :
    R.Asymmetric := by
    sorry

theorem inverse_rightEuclidean_iff :
    RightEuclidean R.inverse ↔ R.LeftEuclidean := by
    sorry

theorem inverse_leftEuclidean_iff :
    LeftEuclidean R.inverse ↔ R.RightEuclidean := by
    sorry

variable [SetModel X] {A : Set X}

/-- Tarski, §30. Every equivalence on A contains the identity on A. -/
theorem id_subset_of_isEquivalenceOn (he : R.IsEquivalenceOn A) :
    id A ⊆ R := by
    sorry

theorem connexOn_iff_reflexiveOn_and_connectedOn :
    R.ConnexOn A ↔ R.ReflexiveOn A ∧ R.ConnectedOn A := by
    sorry

theorem reflexiveOn_field_of_symmetric_of_transitive (hs : R.Symmetric) (ht : R.Transitive) :
    R.ReflexiveOn R.field := by
    sorry

theorem isEquivalenceOn_field_of_symmetric_of_transitive (hs : R.Symmetric) (ht : R.Transitive) :
    R.IsEquivalenceOn R.field := by
    sorry

theorem isEquivalenceOn_iff_reflexiveOn_and_rightEuclidean (h : R ⊆ A ×ˢ A) :
    R.IsEquivalenceOn A ↔ R.ReflexiveOn A ∧ R.RightEuclidean := by
    sorry

theorem isEquivalenceOn_iff_reflexiveOn_and_leftEuclidean (h : R ⊆ A ×ˢ A) :
    R.IsEquivalenceOn A ↔ R.ReflexiveOn A ∧ R.LeftEuclidean := by
    sorry

/-- Tarski's ordering relation in a class, §31. -/
theorem isStrictTotalOrderOn_iff_asymmetric_transitive_connectedOn (h : R ⊆ A ×ˢ A) :
    R.IsStrictTotalOrderOn A ↔ R.Asymmetric ∧ R.Transitive ∧ R.ConnectedOn A := by
    sorry

end Connections

theorem subset_symmetricClosure (R : Relation X X) : R ⊆ R.symmetricClosure := by
    sorry

theorem symmetricClosure_symmetric (R : Relation X X) : R.symmetricClosure.Symmetric := by
    sorry

theorem symmetricClosure_least (h : R ⊆ S) (hs : S.Symmetric) :
    R.symmetricClosure ⊆ S := by
    sorry

section Kernels

variable {Y : Type v} [SetModel (X × Y)] [SetModel (Y × X)] (G : Graph X Y)

theorem kernel_symmetric : Symmetric G.kernel := by
    sorry

theorem kernel_reflexiveOn_domain [SetModel X] : ReflexiveOn G.kernel G.domain := by
    sorry

/-- Sharing an output is a tolerance even for a multivalued graph. -/
theorem kernel_isToleranceOn_domain [SetModel X] : IsToleranceOn G.kernel G.domain := by
    sorry

/-- Single-valuedness suffices for transitivity of the kernel. -/
theorem kernel_isEquivalenceOn_domain [SetModel X] (h : G.SingleValued) :
    IsEquivalenceOn G.kernel G.domain := by
    sorry

end Kernels

end Relation
end Aim
