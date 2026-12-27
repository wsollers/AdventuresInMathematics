import Aim.Relations.Functions.Interface.Involutive
import Aim.SetTheory.Theorems.Product
import Aim.SetTheory.Theorems.Membership
import Aim.Relations.Graph.Theorems.Composition
import Aim.Relations.Relation.Interface.Relation

/-!
# Relations and binary predicates

The two round trips express that the conversions are mutually inverse.
Inclusion of relations corresponds to pointwise implication of predicates.
Together these laws express an order isomorphism.
-/

namespace Aim
namespace Relation

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- A binary predicate and its uncurried form determine the same graph. -/
theorem ofPredicate_eq_graph_ofPredicate_uncurry (P : X → Y → Prop) :
    ofPredicate P = Graph.ofPredicate (Function.uncurry P) := by
    sorry

/-- Currying the graph's membership predicate gives the binary relation. -/
theorem toPredicate_eq_curry_graph_toPredicate (R : Relation X Y) :
    R.toPredicate = Function.curry (Graph.toPredicate R) := by
    sorry

/-- A pair belongs to the graph of `P` exactly when `P` holds at that pair. -/
theorem mem_ofPredicate_iff {P : X → Y → Prop} {x : X} {y : Y} :
    (x, y) ∈ ofPredicate P ↔ P x y := by
    sorry

/-- Two relations are equal if they relate exactly the same pairs. -/
theorem ext {R S : Relation X Y}
    (h : ∀ x y, (x, y) ∈ R ↔ (x, y) ∈ S) : R = S := by
    sorry

/-- Reading the graph of a predicate recovers the original predicate. -/
theorem toPredicate_ofPredicate (P : X → Y → Prop) :
    (ofPredicate P).toPredicate = P := by
    sorry

/-- Taking the graph of the predicate of a relation recovers the relation. -/
theorem ofPredicate_toPredicate (R : Relation X Y) :
    ofPredicate R.toPredicate = R := by
    sorry

/-- Inclusion of relations is equivalent to pointwise implication. -/
theorem subset_iff_toPredicate {R S : Relation X Y} :
    R ⊆ S ↔ ∀ x y, R.toPredicate x y → S.toPredicate x y := by
    sorry

/-- Union corresponds to pointwise disjunction. -/
theorem toPredicate_union (R S : Relation X Y) :
    (R ∪ S).toPredicate = fun x y => R.toPredicate x y ∨ S.toPredicate x y := by
    sorry

/-- Intersection corresponds to pointwise conjunction. -/
theorem toPredicate_inter (R S : Relation X Y) :
    (R ∩ S).toPredicate = fun x y => R.toPredicate x y ∧ S.toPredicate x y := by
    sorry

/-- Taking the converse is an involution on relations from X to itself. -/
theorem inverse_involutive {X : Type u} [SetModel (X × X)] :
    Involutive (fun R : Relation X X => R.inverse) := by
    sorry

end Relation

end Aim
