import Aim.Relations.Functions.Theorems.Involutive
import Aim.Relations.Functions.Interface.Function
import Aim.Relations.Relation.Interface.Properties

/-! # Evaluation, extensionality and conversion exercises -/

namespace Aim
namespace Function

universe u v w

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y] [SetModel (X × Y)]
    {A : Set X} {B : Set Y}

theorem mem_graph_iff (f : Function A B) (x : {x : X // x ∈ A}) (y : Y) :
    (x.val, y) ∈ f.graph ↔ (f.toSubtype x).val = y := by
    sorry

/-- With source and target fixed, the graph determines the function. -/
theorem eq_iff_graph_eq {f g : Function A B} :
    f = g ↔ f.graph = g.graph := by
    sorry

theorem ext {f g : Function A B} (h : ∀ x, f.toSubtype x = g.toSubtype x) :
    f = g := by
    sorry

theorem toSubtype_ofSubtype (f : {x : X // x ∈ A} → {y : Y // y ∈ B}) :
    (ofSubtype f).toSubtype = f := by
    sorry

theorem ofSubtype_toSubtype (f : Function A B) :
    ofSubtype f.toSubtype = f := by
    sorry

theorem toLean_ofLean (f : X → Y) : (ofLean f).toLean = f := by
    sorry

theorem ofLean_toLean (f : Function (Set.univ : Set X) (Set.univ : Set Y)) :
    ofLean f.toLean = f := by
    sorry

theorem toTuple_ofTuple (data : Graph X Y × Set X × Set Y)
    (h : data.1.IsFunctionGraph data.2.1 data.2.2) :
    (ofTuple data h).toTuple = data := by
    sorry

theorem toCorrespondence_isFunction (f : Function A B) : f.toCorrespondence.IsFunction := by
    sorry

theorem ofTuple_toTuple (f : Function A B) :
    ofTuple f.toTuple f.isFunctionGraph = f := by
    sorry

theorem toCorrespondence_ofCorrespondence (Γ : Correspondence X Y) (h : Γ.IsFunction) :
    (ofCorrespondence Γ h).toCorrespondence = Γ := by
    sorry

theorem graph_id [SetModel (X × X)] (A : Set X) :
    (id A).graph = Graph.diagonal A := by
    sorry

theorem graph_comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)]
    {C : Set Z} (g : Function B C) (f : Function A B) :
    (g.comp f).graph = g.graph.comp f.graph := by
    sorry

theorem graph_ofLean (f : X → Y) : (ofLean f).graph = Aim.graph f := by
    sorry

theorem graph_ofMapsTo (f : X → Y) (h : MapsTo f A B) :
    (ofMapsTo f h).graph = (Aim.graph f).restrict A := by
    sorry

theorem graph_restrict (f : Function A B) (S : Set X) (h : S ⊆ A) :
    (f.restrict S h).graph = f.graph.restrict S := by
    sorry

theorem domain_eq_source (f : Function A B) : f.domain = A := by
    sorry

theorem range_subset_target (f : Function A B) : f.range ⊆ B := by
    sorry

theorem mem_fiber_iff (f : Function A B) (x : {x : X // x ∈ A}) (y : Y) :
    x.val ∈ f.fiber y ↔ (f.toFun x).val = y := by
    sorry

section Inverses

variable [SetModel (Y × X)] (f : Function A B)

theorem bijective_iff_inverse_isFunctionGraph :
    f.Bijective ↔ f.graph.inverse.IsFunctionGraph B A := by
    sorry

theorem graph_inverse (h : f.Bijective) :
    (f.inverse h).graph = f.graph.inverse := by
    sorry

theorem inverse_bijective (h : f.Bijective) : (f.inverse h).Bijective := by
    sorry

theorem inverse_comp [SetModel (X × X)] (h : f.Bijective) :
    (f.inverse h).comp f = id A := by
    sorry

theorem comp_inverse [SetModel (Y × Y)] (h : f.Bijective) :
    f.comp (f.inverse h) = id B := by
    sorry

end Inverses

section Involutions

variable [SetModel (X × X)] {f : Function A A}

/-- On the whole type the certificate agrees with the original rule. -/
theorem ofLean_involutive_iff (g : X → X) :
    (ofLean g).Involutive ↔ Aim.Involutive g := by
    sorry

theorem involutive_iff_comp_self :
    f.Involutive ↔ f.comp f = id A := by
    sorry

theorem Involutive.injective (hf : f.Involutive) : f.Injective := by
    sorry

theorem Involutive.surjective (hf : f.Involutive) : f.Surjective := by
    sorry

theorem Involutive.bijective (hf : f.Involutive) : f.Bijective := by
    sorry

/-- An involution supplies its own bijectivity certificate for inversion. -/
theorem Involutive.inverse_eq_self (hf : f.Involutive) :
    f.inverse hf.bijective = f := by
    sorry

end Involutions

section Kernels

variable [SetModel (Y × X)] [SetModel (X × X)] (f : Function A B)

/-- Bourbaki's equivalence relation associated with f, II, §6, no. 2. -/
theorem mem_kernel_iff (a b : {x : X // x ∈ A}) :
    (a.val, b.val) ∈ f.kernel ↔ f.toFun a = f.toFun b := by
    sorry

theorem kernel_isEquivalenceOn : f.kernel.IsEquivalenceOn A := by
    sorry

theorem injective_iff_kernel_eq_diagonal :
    f.Injective ↔ f.kernel = Graph.diagonal A := by
    sorry

end Kernels

end Function
end Aim
