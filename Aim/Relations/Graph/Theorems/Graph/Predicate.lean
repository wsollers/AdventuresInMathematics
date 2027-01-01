import Aim.Relations.Graph.Interface.Graph

/-! # Graphs and predicates on pairs -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- A pair belongs to the graph of `P` exactly when it satisfies `P`. -/
theorem mem_ofPredicate_iff {P : X × Y → Prop} {p : X × Y} :
    p ∈ ofPredicate P ↔ P p := by
    exact Set.mem_setOf_iff


/-- Reading the graph of a predicate on pairs recovers that predicate. -/
theorem toPredicate_ofPredicate (P : X × Y → Prop) :
    (ofPredicate P).toPredicate = P := by
    funext xy
    rw [toPredicate, mem_ofPredicate_iff]

/-- The graph of the membership predicate of `G` is `G` itself. -/
theorem ofPredicate_toPredicate (G : Graph X Y) :
    ofPredicate G.toPredicate = G := by
    rw [ofPredicate]
    apply Set.ext
    intro xy
    rw [Set.mem_setOf_iff]

end Graph
end Aim
