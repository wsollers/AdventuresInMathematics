import Aim.Topology.TopologicalSpaces.TopologicalSpace

/-! # Finite products of topological spaces

Each point of an open set lies in an open coordinate box inside the set.
In dimension zero the empty box contains the unique tuple. -/
namespace Aim

universe u

instance finiteProductTopology {X : Type u} [TopologicalSpace X] {n : Nat} :
    TopologicalSpace (Fin n → X) where
  opens := {U | ∀ x, x ∈ U → ∃ B : Fin n → Set X,
    (∀ i, TopologicalSpace.IsOpen (B i) ∧ x i ∈ B i) ∧
    ∀ y, (∀ i, y i ∈ B i) → y ∈ U}
  isTopology := by sorry

end Aim
