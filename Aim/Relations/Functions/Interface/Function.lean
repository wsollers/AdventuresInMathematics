import Aim.Relations.Functions.Interface.Involutive
import Aim.Relations.Relation.Interface.Relation
import Aim.Relations.Correspondence.Interface.Correspondence
import Aim.SetTheory.Theorems.Product
import Aim.SetTheory.Theorems.Membership

/-!
# Lean functions and functions between sets

The existing operations on Lean arrows use the graph of the rule.
A function between specified sets is a correspondence with certificates
and an evaluator agreeing with its graph. The evaluator makes application
executable when the constructor receives an executable rule.

Bourbaki, *Theory of Sets*, II, §3, no. 4, Definition 9, pp. 81–82.
-/

namespace Aim

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The graph of `f`: the set of pairs `(x, y)` with `y = f x`. -/
def graph (f : X → Y) : Relation X Y :=
    {p | p.2 = f p.1}

/-- The range of `f`: the set of all values `f x`. It is the range of the
graph of `f`.

A sequence is a function, so `range a` is the set of terms of the sequence
`a`. -/
def range [SetModel Y] (f : X → Y) : Set Y :=
    (graph f).range

/-- The image of `A` under `f`: the set of all values `f x` with `x ∈ A`.
It is the image of `A` under the graph of `f`. -/
def image [SetModel X] [SetModel Y] (f : X → Y) (A : Set X) : Set Y :=
    (graph f).image A

/-- The preimage of `B` under `f`: the set of all `x` with `f x ∈ B`. It is
the preimage of `B` under the graph of `f`. -/
def preimage [SetModel X] [SetModel Y] (f : X → Y) (B : Set Y) : Set X :=
    (graph f).preimage B

/-- All solutions of f x = y, expressed through the graph. -/
def fiber [SetModel X] (f : X → Y) (y : Y) : Set X :=
    (graph f).fiber y

/-- The input pairs on which f has equal values. -/
def kernel [SetModel (Y × X)] [SetModel (X × X)] (f : X → Y) : Relation X X :=
    (graph f).kernel

/-- A rule on X sends every member of A into B. -/
def MapsTo [SetModel X] [SetModel Y] (f : X → Y) (A : Set X) (B : Set Y) : Prop :=
    ∀ x, x ∈ A → f x ∈ B

/-- The graph and the two indices determine Bourbaki's triple (G, A, B).
The evaluator agrees with the graph at every member of the source. -/
structure Function {X : Type u} {Y : Type v} [SetModel X] [SetModel Y]
    [SetModel (X × Y)] (A : Set X) (B : Set Y) where
    graph : Graph X Y
    isFunctionGraph : graph.IsFunctionGraph A B
    toFun : {x : X // x ∈ A} → {y : Y // y ∈ B}
    agrees : ∀ x, (x.val, (toFun x).val) ∈ graph

namespace Function

variable [SetModel X] [SetModel Y] {A : Set X} {B : Set Y}

section Views

variable (f : Function A B)

/-- Recover the correspondence without storing a second copy of the endpoints. -/
def toCorrespondence : Correspondence X Y :=
    ⟨f.graph, A, B, f.isFunctionGraph.bounded⟩

abbrev source (_ : Function A B) := A
abbrev target (_ : Function A B) := B
abbrev domain := f.graph.domain
abbrev codomain := f.target
abbrev range := f.graph.range
abbrev image (S : Set X) := f.graph.image S
abbrev preimage (T : Set Y) := f.graph.preimage T
abbrev sectionAt (x : X) := f.graph.sectionAt x
abbrev fiber (y : Y) := f.graph.fiber y
abbrev kernel [SetModel (Y × X)] [SetModel (X × X)] : Relation X X := f.graph.kernel
abbrev Injective := f.graph.Injective
abbrev Surjective := f.graph.SurjectiveOn B
def Bijective : Prop := f.Injective ∧ f.Surjective

abbrev toSubtype := f.toFun

end Views

/-- A self-map of A is involutive when its evaluator is an involution
on the elements of A. No values outside A are needed. -/
def Involutive [SetModel (X × X)] (f : Function A A) : Prop :=
    Aim.Involutive f.toSubtype

/-- Pull a relation on outputs back to the source of a certified function.
Both inputs must occur in the graph, so both belong to A. -/
def pullback [SetModel (X × X)] [SetModel (Y × Y)] (f : Function A B)
    (R : Relation Y Y) : Relation X X :=
    Relation.ofPredicate fun x y =>
        ∃ a b : Y, (x, a) ∈ f.graph ∧ (y, b) ∈ f.graph ∧ (a, b) ∈ R

/-- Keep a supplied evaluator for a certified graph. -/
def ofCertified (G : Graph X Y) (h : G.IsFunctionGraph A B)
    (run : {x : X // x ∈ A} → {y : Y // y ∈ B})
    (agree : ∀ x, (x.val, (run x).val) ∈ G) : Function A B :=
    ⟨G, h, run, agree⟩

/-- With only a graph, select the unique output at each input. -/
noncomputable def ofGraph (G : Graph X Y) (h : G.IsFunctionGraph A B) : Function A B :=
    ofCertified G h (fun x =>
        let hx := h.total x.val x.property
        ⟨Classical.choose hx, (Set.mem_prod_iff.mp (h.bounded (Classical.choose_spec hx))).2⟩)
        (fun x => Classical.choose_spec (h.total x.val x.property))

noncomputable def ofCorrespondence (Γ : Correspondence X Y) (h : Γ.IsFunction) :
    Function Γ.source Γ.target :=
    ofGraph Γ.graph h

/-- Bourbaki's order of the three entries. -/
noncomputable def ofTuple (data : Graph X Y × Set X × Set Y)
    (h : data.1.IsFunctionGraph data.2.1 data.2.2) : Function data.2.1 data.2.2 :=
    ofGraph data.1 h

def toTuple (f : Function A B) : Graph X Y × Set X × Set Y :=
    f.toCorrespondence.toTuple

/-- Form the graph on A without evaluating the rule outside A. -/
def ofSubtype (f : {x : X // x ∈ A} → {y : Y // y ∈ B}) : Function A B :=
    ofCertified {p : X × Y | ∃ hx : p.1 ∈ A, (f ⟨p.1, hx⟩).val = p.2} (by
        refine ⟨?_, ?_, ?_⟩
        ·
            intro p hp
            obtain ⟨hx, he⟩ := Set.mem_setOf_iff.mp hp
            exact Set.mem_prod_iff.mpr ⟨hx, he ▸ (f ⟨p.1, hx⟩).property⟩
        ·
            intro x hx
            exact ⟨(f ⟨x, hx⟩).val, Set.mem_setOf_iff.mpr ⟨hx, rfl⟩⟩
        ·
            intro x y z hy hz
            obtain ⟨_, ey⟩ := Set.mem_setOf_iff.mp hy
            obtain ⟨_, ez⟩ := Set.mem_setOf_iff.mp hz
            exact ey.symm.trans ez)
        f (fun x => Set.mem_setOf_iff.mpr ⟨x.property, rfl⟩)

/-- Retain the native program and the existing graph of the Lean arrow. -/
def ofLean (f : X → Y) : Function (Set.univ : Set X) (Set.univ : Set Y) :=
    ofCertified (Aim.graph f) (by
        refine ⟨?_, ?_, ?_⟩
        ·
            intro p _
            exact Set.mem_prod_iff.mpr ⟨Set.mem_univ, Set.mem_univ⟩
        ·
            intro x _
            exact ⟨f x, Set.mem_setOf_iff.mpr rfl⟩
        ·
            intro x y z hy hz
            exact (Set.mem_setOf_iff.mp hy).trans (Set.mem_setOf_iff.mp hz).symm)
        (fun x => ⟨f x.val, Set.mem_univ⟩) (fun _ => Set.mem_setOf_iff.mpr rfl)

/-- Ordinary application when the source is a whole type. Use
`f.toSubtype ⟨x, hx⟩` for a specified source, or to retain the proof that the
output belongs to B. -/
def toLean (f : Function (Set.univ : Set X) B) (x : X) : Y :=
    (f.toSubtype ⟨x, Set.mem_univ⟩).val

instance : CoeFun (Function (Set.univ : Set X) B)
    (fun _ => X → Y) := ⟨toLean⟩

/-- Use a global rule on A with target B. The graph forgets all other inputs. -/
def ofMapsTo (f : X → Y) (h : MapsTo f A B) : Function A B :=
    ofCertified ((Aim.graph f).restrict A) (by
        refine ⟨?_, ?_, ?_⟩
        ·
            intro p hp
            obtain ⟨hf, hx⟩ := Set.mem_setOf_iff.mp hp
            have he := Set.mem_setOf_iff.mp hf
            exact Set.mem_prod_iff.mpr ⟨hx, he ▸ h p.1 hx⟩
        ·
            intro x hx
            exact ⟨f x, Set.mem_setOf_iff.mpr ⟨Set.mem_setOf_iff.mpr rfl, hx⟩⟩
        ·
            intro x y z hy hz
            exact (Set.mem_setOf_iff.mp (Set.mem_setOf_iff.mp hy).1).trans
                (Set.mem_setOf_iff.mp (Set.mem_setOf_iff.mp hz).1).symm)
        (fun x => ⟨f x.val, h x.val x.property⟩)
        (fun x => Set.mem_setOf_iff.mpr ⟨Set.mem_setOf_iff.mpr rfl, x.property⟩)

/-- Restrict an existing function to a smaller source, keeping its target. -/
def restrict (f : Function A B) (S : Set X) (h : S ⊆ A) : Function S B :=
    ofCertified (f.graph.restrict S) (by
        refine ⟨?_, ?_, ?_⟩
        ·
            intro p hp
            obtain ⟨hf, hx⟩ := Set.mem_setOf_iff.mp hp
            exact Set.mem_prod_iff.mpr ⟨hx, (Set.mem_prod_iff.mp (f.isFunctionGraph.bounded hf)).2⟩
        ·
            intro x hx
            exact ⟨_, Set.mem_setOf_iff.mpr ⟨f.agrees ⟨x, h hx⟩, hx⟩⟩
        ·
            intro x y z hy hz
            exact f.isFunctionGraph.singleValued x y z
                (Set.mem_setOf_iff.mp hy).1 (Set.mem_setOf_iff.mp hz).1)
        (fun x => f.toFun ⟨x.val, h x.property⟩)
        (fun x => Set.mem_setOf_iff.mpr ⟨f.agrees ⟨x.val, h x.property⟩, x.property⟩)

/-- The identity mapping of `A`. -/
def id (A : Set X) [SetModel (X × X)] : Function A A where
    graph := Graph.diagonal A
    isFunctionGraph := {
        bounded := fun ⟨_, _⟩ hp => by
            have hd := Graph.mem_diagonal_iff.mp hp
            exact Set.mem_prod_iff.mpr ⟨hd.1, hd.2 ▸ hd.1⟩
        total := fun x hx => ⟨x, Graph.mem_diagonal_iff.mpr ⟨hx, rfl⟩⟩
        singleValued := fun _ _ _ h₁ h₂ =>
            (Graph.mem_diagonal_iff.mp h₁).2.symm.trans (Graph.mem_diagonal_iff.mp h₂).2 }
    toFun := fun x => x
    agrees := fun x => Graph.mem_diagonal_iff.mpr ⟨x.property, rfl⟩

/-- `f` first, then `g`. The program is composed too, so it still runs. -/
def comp {Z : Type w} [SetModel Z] [SetModel (Y × Z)] [SetModel (X × Z)] {C : Set Z}
    (g : Function B C) (f : Function A B) : Function A C where
    graph := g.graph.comp f.graph
    isFunctionGraph := {
        bounded := fun ⟨_, _⟩ hp => by
            obtain ⟨y, h₁, h₂⟩ := Set.mem_setOf_iff.mp hp
            exact Set.mem_prod_iff.mpr
                ⟨(Set.mem_prod_iff.mp (f.isFunctionGraph.bounded h₁)).1,
                    (Set.mem_prod_iff.mp (g.isFunctionGraph.bounded h₂)).2⟩
        total := fun x hx =>
            ⟨_, Set.mem_setOf_iff.mpr ⟨_, f.agrees ⟨x, hx⟩, g.agrees (f.toFun ⟨x, hx⟩)⟩⟩
        singleValued := fun x z₁ z₂ h₁ h₂ => by
            obtain ⟨y₁, a₁, b₁⟩ := Set.mem_setOf_iff.mp h₁
            obtain ⟨y₂, a₂, b₂⟩ := Set.mem_setOf_iff.mp h₂
            have hy : y₁ = y₂ := f.isFunctionGraph.singleValued x y₁ y₂ a₁ a₂
            subst hy
            exact g.isFunctionGraph.singleValued y₁ z₁ z₂ b₁ b₂ }
    toFun := fun x => g.toFun (f.toFun x)
    agrees := fun x => Set.mem_setOf_iff.mpr ⟨_, f.agrees x, g.agrees (f.toFun x)⟩

/-- The inverse mapping. It asks for a proof of bijectivity, because the
inverse graph is a function graph from `B` to `A` only then. Its graph is
the inverse graph. It uses choice, since injectivity gives no program for solving
`f x = y`. -/
noncomputable def inverse [SetModel (Y × X)] (f : Function A B) (h : f.Bijective) :
    Function B A :=
    ofGraph f.graph.inverse {
        bounded := fun ⟨_, _⟩ hp => by
            have hf := Set.mem_setOf_iff.mp hp
            have hAB := Set.mem_prod_iff.mp (f.isFunctionGraph.bounded hf)
            exact Set.mem_prod_iff.mpr ⟨hAB.2, hAB.1⟩
        total := fun y hy => by
            obtain ⟨x, hx⟩ := h.2 y hy
            exact ⟨x, Set.mem_setOf_iff.mpr hx⟩
        singleValued := fun y x₁ x₂ h₁ h₂ => by
            have ha := Set.mem_setOf_iff.mp h₁
            have hb := Set.mem_setOf_iff.mp h₂
            exact h.1 y x₁ x₂ ha hb }

end Function
end Aim
