import Aim.Relations.Graph.Interface.Graph

/-!
# When a graph defines a function

Totality asks for at least one output at each input. Single-valuedness
asks for at most one. The corresponding questions about inputs at a fixed
output give surjectivity and injectivity.
-/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- Every input in `X` has at least one output. -/
def Total (G : Graph X Y) : Prop :=
    ∀ x : X, ∃ y : Y, (x, y) ∈ G

/-- Every input in `A` has at least one output. Inputs outside `A` are unrestricted. -/
def TotalOn [SetModel X] (G : Graph X Y) (A : Set X) : Prop :=
    ∀ x : X, x ∈ A → ∃ y : Y, (x, y) ∈ G

/-- A graph is functional when each input has at most one output.
An input may have no output at all. -/
def SingleValued (G : Graph X Y) : Prop :=
    ∀ x : X, ∀ y₁ y₂ : Y, (x, y₁) ∈ G → (x, y₂) ∈ G → y₁ = y₂

/-- Every element of `Y` occurs as an output. -/
def Surjective (G : Graph X Y) : Prop :=
    ∀ y : Y, ∃ x : X, (x, y) ∈ G

/-- Every element of `B` occurs as an output. Outputs outside `B` are unrestricted. -/
def SurjectiveOn [SetModel Y] (G : Graph X Y) (B : Set Y) : Prop :=
    ∀ y : Y, y ∈ B → ∃ x : X, (x, y) ∈ G

/-- Each output has at most one input. An input may have several outputs. -/
def Injective (G : Graph X Y) : Prop :=
    ∀ y : Y, ∀ x₁ x₂ : X, (x₁, y) ∈ G → (x₂, y) ∈ G → x₁ = x₂

/-- A bijective graph pairs each element of `X` with exactly one element
of `Y` and each element of `Y` with exactly one element of `X`. -/
def Bijective (G : Graph X Y) : Prop :=
    (G.Total ∧ G.SingleValued) ∧ (G.Surjective ∧ G.Injective)

/-- `G` is the graph of a function from `A` to `B`. All pairs lie in
`A ×ˢ B` and each input in `A` has exactly one output. The range may be
a proper subset of `B`. -/
structure IsFunctionGraph [SetModel X] [SetModel Y] (G : Graph X Y)
    (A : Set X) (B : Set Y) : Prop where
    bounded : G ⊆ A ×ˢ B
    total : G.TotalOn A
    singleValued : G.SingleValued

/-- A bijection from `A` onto `B` is a function graph from `A` to `B`
in which every element of `B` has exactly one input. -/
def BijectiveOn [SetModel X] [SetModel Y] (G : Graph X Y)
    (A : Set X) (B : Set Y) : Prop :=
    G.IsFunctionGraph A B ∧ G.SurjectiveOn B ∧ G.Injective

end Graph
end Aim
