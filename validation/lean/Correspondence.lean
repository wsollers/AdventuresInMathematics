import Aim.SetTheory.SetTheoryAggregator
import Aim.Relations.Correspondence.Interface.Correspondence

/-!
# Correspondence construction and examples

Run `lake env lean validation/lean/Correspondence.lean` from the project root.
-/

open Aim
open scoped Aim

section Construction

universe u v

variable {X : Type u} {Y : Type v} [SetModel X] [SetModel Y] [SetModel (X × Y)]
variable (G : Graph X Y) (A : Set X) (B : Set Y) (h : G ⊆ A ×ˢ B)

example : Correspondence X Y := Γ(G, A, B) h
example : Γ(G, A, B) h = (⟨G, A, B, h⟩ : Correspondence X Y) := by rfl
example : (Correspondence.ofTuple (G, A, B) h).toTuple = (G, A, B) := by rfl
example (Γ : Correspondence X Y) : Correspondence.ofTuple Γ.toTuple Γ.bounded = Γ := by rfl
example [SetModel (Y × X)] :
    (Γ(G, A, B) h).inverse.toTuple = (G.inverse, B, A) := by rfl
example [SetModel (X × X)] :
    (Correspondence.id A).toTuple = (Graph.diagonal A, A, A) := by rfl

end Construction

section Targets

private def G : Graph Nat Nat := {(0, 1)}

private def narrow : Correspondence Nat Nat :=
    Γ(G, {0}, {1}) (by
        intro p hp
        have he : p = (0, 1) := Set.mem_singleton_iff.mp hp
        subst p
        exact Set.mem_prod_iff.mpr ⟨rfl, rfl⟩)

private def wide : Correspondence Nat Nat :=
    Γ(G, {0}, Set.univ) (by
        intro p hp
        have he : p = (0, 1) := Set.mem_singleton_iff.mp hp
        subst p
        exact Set.mem_prod_iff.mpr ⟨rfl, Set.mem_univ⟩)

example : narrow.graph = wide.graph := by rfl
example : narrow.source = wide.source := by rfl
example : narrow ≠ wide := by
    intro he
    have ht := congrArg Correspondence.target he
    have hz : 0 ∈ narrow.target := ht.symm ▸ (show 0 ∈ wide.target from Set.mem_univ)
    exact Nat.zero_ne_one (Set.mem_singleton_iff.mp hz)

example : narrow.Surjective := by
    intro y hy
    have he : y = 1 := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨0, rfl⟩

example : ¬ wide.Surjective := by
    intro hs
    obtain ⟨x, hx⟩ := hs 0 Set.mem_univ
    have he : (x, 0) = (0, 1) := Set.mem_singleton_iff.mp hx
    exact Nat.zero_ne_one (congrArg Prod.snd he)

example : (narrow.comp (Correspondence.id narrow.source) rfl).target = narrow.target := by rfl
example : (1, 0) ∈ narrow.inverse.graph := by rfl
example : 0 ∈ narrow.preimage {1} := by exact ⟨1, rfl, rfl⟩

end Targets

noncomputable section ZFC

open scoped Aim.ZFCSet

variable (A B : ZFCSet)
local notation "X" => ZFCSet.Members A
local notation "Y" => ZFCSet.Members B

example (Γ : Correspondence X Y) : ZFCSet.Subsets (Y × X) := Γ.inverse.graph
example (Γ : Correspondence X Y) : ZFCSet.Subsets Y := Γ.image Γ.source
example (Γ : Correspondence X Y) : ZFCSet.Subsets (X × X) :=
    (Correspondence.id Γ.source).graph

end ZFC
