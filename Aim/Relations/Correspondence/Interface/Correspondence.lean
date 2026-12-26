import Aim.Relations.Graph.Interface.FunctionGraph
import Aim.Relations.Graph.Theorems.Composition

/-!
# Correspondences

Bourbaki, *Theory of Sets*, II, §3, nos. 1–3, pp. 76–80.
The source and target are part of the triple. Its graph determines
the domain and range, which may be smaller than the declared sets.
-/

namespace Aim

universe u v w

/-- A correspondence Γ = (G, A, B) has a graph contained in A × B.
The last field certifies the three mathematical entries. -/
structure Correspondence (X : Type u) (Y : Type v)
    [SetModel X] [SetModel Y] [SetModel (X × Y)] where
    graph : Graph X Y
    source : Set X
    target : Set Y
    bounded : graph ⊆ source ×ˢ target

namespace Correspondence

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y] [SetModel (X × Y)]

/-- Package a triple in Bourbaki's order, with its containment certificate. -/
def ofTuple (data : Graph X Y × Set X × Set Y)
    (h : data.1 ⊆ data.2.1 ×ˢ data.2.2) : Correspondence X Y :=
    ⟨data.1, data.2.1, data.2.2, h⟩

/-- Forget the certificate and recover the ordered triple. -/
def toTuple (Γ : Correspondence X Y) : Graph X Y × Set X × Set Y :=
    (Γ.graph, Γ.source, Γ.target)

variable (Γ : Correspondence X Y)

abbrev domain := Γ.graph.domain
abbrev range := Γ.graph.range
abbrev image (S : Set X) := Γ.graph.image S
abbrev preimage (T : Set Y) := Γ.graph.preimage T
abbrev sectionAt (x : X) := Γ.graph.sectionAt x
abbrev fiber (y : Y) := Γ.graph.fiber y

/-- Every element of the declared source has an output. -/
def Total : Prop := Γ.graph.TotalOn Γ.source

abbrev SingleValued := Γ.graph.SingleValued
abbrev Injective := Γ.graph.Injective

/-- Every element of the declared target occurs, even if some inputs
are unrelated or have several outputs. -/
def Surjective : Prop := Γ.graph.SurjectiveOn Γ.target

/-- A correspondence is a function when its graph defines a function
from its source to its target. -/
def IsFunction : Prop := Γ.graph.IsFunctionGraph Γ.source Γ.target

def Bijective : Prop := Γ.graph.BijectiveOn Γ.source Γ.target

/-- Reverse every pair and exchange the declared source and target. The
inverse of `(G, A, B)` is `(G⁻¹, B, A)`. Bourbaki, *Theory of Sets*, II,
§3, no. 2, p. 78. -/
def inverse [SetModel (Y × X)] : Correspondence Y X :=
    ⟨Γ.graph.inverse, Γ.target, Γ.source, Graph.inverse_subset_prod Γ.bounded⟩

/-- The identity correspondence on A has the diagonal of A as its graph. -/
def id [SetModel (X × X)] (A : Set X) : Correspondence X X :=
    ⟨Graph.diagonal A, A, A, Graph.diagonal_subset_prod A⟩

/-- Follow Γ first, then Ψ. Their declared middle sets must agree. -/
def comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)]
    (Ψ : Correspondence Y Z) (Γ : Correspondence X Y)
    (h : Γ.target = Ψ.source) : Correspondence X Z :=
    ⟨Ψ.graph.comp Γ.graph, Γ.source, Ψ.target,
        Graph.comp_subset_prod Ψ.bounded (h ▸ Γ.bounded)⟩

end Correspondence

/-- With `h : G ⊆ A ×ˢ B`, write `Γ(G, A, B) h` for the certified triple. -/
scoped notation:max "Γ(" G ", " A ", " B ")" => Correspondence.ofTuple (G, A, B)

end Aim
