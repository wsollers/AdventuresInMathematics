import Aim.Relations.Correspondence.Interface.Correspondence
import Aim.Relations.Graph.Theorems.FunctionGraph

/-! # Equality, properties and identities of correspondences -/

namespace Aim
namespace Correspondence

universe u v w

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y] [SetModel (X × Y)]
variable {Γ Γ' : Correspondence X Y}

theorem domain_subset_source (Γ : Correspondence X Y) : Γ.domain ⊆ Γ.source := by
    sorry

theorem range_subset_target (Γ : Correspondence X Y) : Γ.range ⊆ Γ.target := by
    sorry

/-- A graph alone need not determine either declared set. -/
theorem eq_iff :
    Γ = Γ' ↔ Γ.graph = Γ'.graph ∧ Γ.source = Γ'.source ∧ Γ.target = Γ'.target := by
    sorry

theorem ext (hG : Γ.graph = Γ'.graph) (hA : Γ.source = Γ'.source)
    (hB : Γ.target = Γ'.target) : Γ = Γ' := by
    sorry

theorem total_iff_domain_eq_source : Γ.Total ↔ Γ.domain = Γ.source := by
    sorry

theorem surjective_iff_range_eq_target : Γ.Surjective ↔ Γ.range = Γ.target := by
    sorry

theorem surjective_iff_image_source_eq_target :
    Γ.Surjective ↔ Γ.image Γ.source = Γ.target := by
    sorry

theorem isFunction_iff : Γ.IsFunction ↔ Γ.Total ∧ Γ.SingleValued := by
    sorry

section Inverse

variable [SetModel (Y × X)]

/-- The inverse of `(G, A, B)` has the graph `G⁻¹`. Its source is `B` and its
target is `A`. Bourbaki, *Theory of Sets*, II, §3, no. 2, p. 78. -/
theorem graph_inverse (Γ : Correspondence X Y) : Γ.inverse.graph = Γ.graph.inverse := by
    sorry

theorem inverse_inverse (Γ : Correspondence X Y) : Γ.inverse.inverse = Γ := by
    sorry

/-- Images under the inverse exist even when the inverse is multivalued. -/
theorem preimage_eq_image_inverse (Γ : Correspondence X Y) (T : Set Y) :
    Γ.preimage T = Γ.inverse.image T := by
    sorry

theorem inverse_total_iff : Γ.inverse.Total ↔ Γ.Surjective := by
    sorry

theorem inverse_singleValued_iff : Γ.inverse.SingleValued ↔ Γ.Injective := by
    sorry

theorem bijective_iff : Γ.Bijective ↔ Γ.IsFunction ∧ Γ.inverse.IsFunction := by
    sorry

end Inverse

section Identity

/-- The identity correspondence is `(Δ_A, A, A)`. Bourbaki, *Theory of Sets*,
II, §3, no. 3, Definition 8, p. 80. -/
theorem graph_id [SetModel (X × X)] (A : Set X) : (id A).graph = Graph.diagonal A := by
    sorry

theorem inverse_id [SetModel (X × X)] (A : Set X) : (id A).inverse = id A := by
    sorry

theorem comp_id [SetModel (X × X)] (Γ : Correspondence X Y) :
    Γ.comp (id Γ.source) rfl = Γ := by
    sorry

theorem id_comp [SetModel (Y × Y)] (Γ : Correspondence X Y) :
    (id Γ.target).comp Γ rfl = Γ := by
    sorry

end Identity

/-- The composite has the composite graph, the source of `Γ` and the target of
`Ψ`. Bourbaki, *Theory of Sets*, II, §3, no. 3, Definition 7, p. 80. -/
theorem graph_comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)]
    (Ψ : Correspondence Y Z) (Γ : Correspondence X Y) (h : Γ.target = Ψ.source) :
    (Ψ.comp Γ h).graph = Ψ.graph.comp Γ.graph := by
    sorry

/-- Take the image under `Γ` first and then under `Ψ`. -/
theorem image_comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)]
    (Ψ : Correspondence Y Z) (Γ : Correspondence X Y) (h : Γ.target = Ψ.source) (S : Set X) :
    (Ψ.comp Γ h).image S = Ψ.image (Γ.image S) := by
    sorry

theorem inverse_comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel (Z × X)] [SetModel (Z × Y)] [SetModel (Y × X)]
    (Ψ : Correspondence Y Z) (Γ : Correspondence X Y) (h : Γ.target = Ψ.source) :
    (Ψ.comp Γ h).inverse = Γ.inverse.comp Ψ.inverse h.symm := by
    sorry

end Correspondence
end Aim
