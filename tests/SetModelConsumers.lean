import Aim.SetTheory.SetTheoryAggregator
import Aim.OrderTheory.OrderTheoryAggregator
import Aim.Relations.RelationsAggregator
import Aim.Algebra.Operations.Theorems.LawOfComposition
import Aim.Algebra.Structures.Field
import Aim.Algebra.Theorems.PositiveCone
import Aim.NumberSystems.NaturalNumbers.Theorems.Axioms
import Aim.PeanoSystem.Theorems.IsPeanoSystem
import Aim.Analysis.RealLine.Bounds.Bounds
import Aim.Analysis.RealLine.Balls
import Aim.Geometry.AnalyticGeometry.Lines.LineDistances
import Aim.NormedSpaces.Spaces.NormedR2

/-! Check the set model used by consumers, including products, collections
and the completeness law. A typed fallback would invalidate the carrier checks. -/

open Aim
open scoped Aim

universe u v

example {X : Type u} {Y : Type v} : Relation X Y = TypedSet (X × Y) := by rfl

-- Neither an order on X nor a set model on either factor is needed for graphs.
example {X : Type u} {Y : Type v} [SetModel (X × Y)] (f : X → Y) :
    (graph f).Total ∧ (graph f).SingleValued := by
    exact ⟨graph_total f, graph_singleValued f⟩

example {F : Type u} [SetModel F] [CompleteOrderedField F] : IsOrderComplete F := by
    infer_instance

example {N : Type u} [SetModel N] [NaturalNumbers N] (S : Set N)
    (hz : (0 : N) ∈ S) (hs : ∀ n : N, n ∈ S → succ n ∈ S) : ∀ n : N, n ∈ S := by
    exact NaturalNumbers.mem_of_zero_mem_of_succ_mem S hz hs

-- The scalar model and the models for points and pairs of points are independent.
noncomputable section
variable {F : Type u} [SetModel F] [CompleteOrderedField F]

example : R2 F = Aim.Vector F 2 := by rfl
example : NormedSpace (R2 F) F := by
    infer_instance

variable [SetModel (R2 F)]

example (a b c : F) (h : a ≠ 0 ∨ b ≠ 0) : Set (R2 F) := by
    exact generalLine a b c h

example [SetModel (R2 F × R2 F)] (d : R2 F) (S : Set (R2 F)) :
    translateBy d S = image (fun p => p + d) S := by rfl

example [SetModel (Set (R2 F))] : MetricSpace (R2 F) F := by
    exact (Vector.euclideanMetric (F := F) 2).toMetricSpace
end

noncomputable section
open scoped Aim.ZFCSet

variable (A B : ZFCSet)

local notation "X₁" => ZFCSet.Members A
local notation "X₂" => ZFCSet.Members B

example : Relation X₁ X₂ = ZFCSet.Subsets (X₁ × X₂) := by rfl
example (R : Relation X₁ X₂) : ZFCSet.Subsets X₁ := by
    exact R.domain
example (R : Relation X₁ X₂) : ZFCSet.Subsets X₂ := by
    exact R.range
example (R : Relation X₁ X₂) : ZFCSet.Subsets (X₂ × X₁) := by
    exact R.inverse

example (R S : Relation X₁ X₂) : (R ∪ S).domain = R.domain ∪ S.domain := by
    exact Graph.domain_union R S

example (R : Relation X₁ X₂) (T : Set X₂) : R.preimage T = R.inverse.image T := by
    exact Graph.preimage_eq_image_inverse R T

example (R : Relation X₁ X₂) (S : Set X₁) : R.TotalOn S ↔ S ⊆ R.domain := by
    exact Relation.totalOn_iff_subset_domain

example (f : X₁ → X₂) : ZFCSet.Subsets (X₁ × X₂) := by
    exact graph f
example (f : X₁ → X₂) (x : X₁) (y : X₂) : (x, y) ∈ graph f ↔ y = f x := by
    exact mem_graph_iff
example (f : X₁ → X₂) : range f = (graph f).range := by rfl
example (f : X₁ → X₂) (S : Set X₁) : image f S = (graph f).image S := by rfl
example (f : X₁ → X₂) (T : Set X₂) : preimage f T = (graph f).preimage T := by rfl
example (op : BinaryOperation X₁) : ZFCSet.Subsets ((X₁ × X₁) × X₁) := by
    exact op.toRelation

example (S T : Set X₁) : S ≤ T ↔ S ⊆ T := by
    exact Set.le_iff_subset
example (C : Collection X₁) (S : Set X₁) :
    IsLeast C S ↔ S ∈ C ∧ ∀ T, T ∈ C → S ⊆ T := by
    exact Set.isLeast_iff_forall_subset
example (S T U : Set X₁) : U ∈ Set.Icc S T ↔ S ≤ U ∧ U ≤ T := by
    exact Set.mem_Icc_iff
example [LE X₁] [IsOrderComplete X₁] (S : Set X₁)
    (hne : ∃ x, x ∈ S) (hb : BddBelow S) : ∃ a, IsGLB S a := by
    exact exists_isGLB hne hb
example (C : Collection X₁) : Prop := by
    exact IsChain C
example (C : Collection X₁) : Prop := by
    exact C.IsClosureSystem
example (C : Collection X₁) (S : Set X₁) : ZFCSet.Subsets X₁ := by
    exact C.generate S
example (F : Set X₁ → Set X₁) : ZFCSet.Subsets X₁ := by
    exact generatedSet F

example (a : X₁) (f : X₁ → X₁) : ZFCSet.Subsets X₁ := by
    exact generatedFrom a (graph f)

example (a : X₁) (f : X₁ → X₁) (S : Set X₁) (h : IsPeanoSystem S f a) :
    S = generatedFrom a (graph f) := by
    exact h.generated

example [OrderedField X₁] : IsPositiveCone (positiveCone X₁) := by
    exact isPositiveCone_positiveCone X₁

example [OrderedField X₁] (x ε : X₁) (h : 0 < ε) : ZFCSet.Subsets X₁ := by
    exact EpsilonNeighborhood x ε h

example [LE X₁] (S : Set X₁) (x : X₁) : IsSup S x ↔ IsLUB S x := by rfl

example : ZFCSet.Subsets (Set X₁) := by
    exact IndiscreteTopology (X := X₁)

example [TopologicalSpace X₁] (S : Set X₁) : ZFCSet.Subsets X₁ := by
    exact TopologicalSpace.closure S

example [OrderedField X₂] [MetricSpace X₁ X₂] (S T : Set X₁) : ZFCSet.Subsets X₂ := by
    exact MetricSpace.pairDistances S T

example [OrderedField X₂] [MetricSpace X₁ X₂] (x : X₁) (r : X₂) :
    x ∈ openBall x r ↔ 0 < r := by
    exact center_mem_openBall

end

example (A B : ZFCSet) :
    Relation (ZFCSet.Members A) (ZFCSet.Members B) =
        TypedSet (ZFCSet.Members A × ZFCSet.Members B) := by rfl
