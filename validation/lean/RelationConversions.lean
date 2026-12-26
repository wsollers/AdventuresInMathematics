import Aim.SetTheory.SetTheoryAggregator
import Aim.Relations.Graph.Interface.FunctionGraph
import Aim.Relations.Relation.Interface.Relation

/-!
# Lean predicates, graphs and relations

Run `lake env lean validation/lean/RelationConversions.lean` from the root.
These examples use the interfaces without importing the graph or relation
theorem exercises.
-/

open Aim
open scoped Aim

section Typed

-- A predicate on pairs can be read back as a Lean predicate or as a relation.
private def hasLength (p : String × Nat) : Prop := p.1.length = p.2

private def lengths : Graph String Nat := Graph.ofPredicate hasLength

example : lengths.toPredicate = hasLength := by rfl
example : Graph.ofPredicate lengths.toPredicate = lengths := by rfl
example : Relation.ofPredicate (Function.curry hasLength) = lengths := by rfl
example : Relation.toPredicate lengths "abc" 3 := by rfl
example : ¬ Relation.toPredicate lengths "abc" 2 := by
    change ¬ ("abc".length = 2)
    decide

-- Use an ordinary Lean relation in both directions, preserving argument order.
private def smaller : Relation Nat Nat := Relation.ofPredicate (· < ·)

example : smaller.toPredicate = ((· < ·) : Nat → Nat → Prop) := by rfl
example : Relation.ofPredicate smaller.toPredicate = smaller := by rfl
example : Graph.toPredicate smaller = Function.uncurry smaller.toPredicate := by rfl
example : Graph.toPredicate smaller (2, 5) := by
    change 2 < 5
    decide
example : ¬ Graph.toPredicate smaller (5, 2) := by
    change ¬ (5 < 2)
    decide

-- A binary operation supplies a pair as its input and a single output.
private def sums : Graph (Nat × Nat) Nat :=
    Relation.ofPredicate (fun p n => p.1 + p.2 = n)

example : sums.toPredicate ((2, 3), 5) := by rfl
example : Relation.toPredicate sums (2, 3) 5 := by rfl

-- Each pair has one sum. A sum can have several decompositions.
example : sums.Total := fun p => ⟨p.1 + p.2, rfl⟩
example : sums.SingleValued := fun _ _ _ h k => h.symm.trans k
example : sums.Surjective := fun n => ⟨(n, 0), rfl⟩
example : ¬ sums.Injective := by
    intro h
    exact (by decide : (2, 3) ≠ (1, 4)) (h 5 (2, 3) (1, 4) rfl rfl)
example : ¬ sums.inverse.SingleValued := by
    intro h
    exact (by decide : (2, 3) ≠ (1, 4)) (h 5 (2, 3) (1, 4) rfl rfl)

-- The inverse reaches every pair and each pair determines its sum.
-- It still fails the forward uniqueness test for a bijection.
example : sums.inverse.Surjective ∧ sums.inverse.Injective :=
    ⟨fun p => ⟨p.1 + p.2, rfl⟩, fun _ _ _ h k => h.symm.trans k⟩
example : ¬ sums.inverse.Bijective := by
    intro h
    exact (by decide : (2, 3) ≠ (1, 4)) (h.1.2 5 (2, 3) (1, 4) rfl rfl)

example : (Relation.ofPredicate (fun x y : Bool => x = y)).Bijective :=
    ⟨⟨fun x => ⟨x, rfl⟩, fun _ _ _ h k => h.symm.trans k⟩,
        ⟨fun y => ⟨y, rfl⟩, fun _ _ _ h k => h.trans k.symm⟩⟩

-- Product symmetry exchanges the input pair as a whole with the sum.
example : productSymmetry ((2, 3), 5) = (5, (2, 3)) := by rfl
example : (5, (2, 3)) ∈ sums.inverse := by rfl
example : (5, (1, 4)) ∈ sums.inverse := by rfl
example : lengths.inverse.inverse = lengths := by rfl
example : Relation.toPredicate smaller.inverse 5 2 := by
    change 2 < 5
    decide

-- A section fixes an input. A fiber fixes an output.
example : 5 ∈ sums.sectionAt (2, 3) := by rfl
example : (1, 4) ∈ sums.fiber 5 := by rfl
example : 5 ∈ sums.image {(2, 3)} := by
    exact ⟨(2, 3), rfl, rfl⟩
example : (1, 4) ∈ sums.preimage {5} := by
    exact ⟨5, rfl, rfl⟩
example : (1, 4) ∈ sums.inverse.image {5} := by
    exact ⟨5, rfl, rfl⟩
example : 5 ∈ sums.inverse.preimage {(2, 3)} := by
    exact ⟨(2, 3), rfl, rfl⟩

-- The same inputs and outputs using the alternative constructions.
example : 5 ∈ sums.sectionAtViaImage (2, 3) := by
    exact ⟨(2, 3), rfl, rfl⟩
example : (1, 4) ∈ sums.fiberViaPreimage 5 := by
    exact ⟨5, rfl, rfl⟩
example : (1, 4) ∈ sums.fiberViaInverse 5 := by rfl
example : (1, 4) ∈ sums.preimageViaInverse {5} := by
    exact ⟨5, rfl, rfl⟩
example : 5 ∈ sums.imageViaProjection {(2, 3)} := by
    exact ⟨(2, 3), rfl, rfl, trivial⟩
example : (1, 4) ∈ sums.preimageViaProjection {5} := by
    exact ⟨5, rfl, trivial, rfl⟩

-- Addition followed by its inverse relates two inputs with the same sum.
example : ((2, 3), (1, 4)) ∈ sums.inverse.comp sums := by
    exact ⟨5, rfl, rfl⟩

-- In the other order the intermediate value is an input pair.
example : (5, 5) ∈ sums.comp sums.inverse := by
    exact ⟨(2, 3), rfl, rfl⟩

end Typed

noncomputable section ZFC

open scoped Aim.ZFCSet

variable (A B : ZFCSet)
local notation "X" => ZFCSet.Members A
local notation "Y" => ZFCSet.Members B

-- A fallback to the default typed model would fail these carrier checks.
example (P : X × Y → Prop) : ZFCSet.Subsets (X × Y) := Graph.ofPredicate P
example (R : X → Y → Prop) : ZFCSet.Subsets (X × Y) := Relation.ofPredicate R
example (G : Graph X Y) : ZFCSet.Subsets (Y × X) := G.inverse
example (G : Graph X Y) : ZFCSet.Subsets (X × Y) := G.inverse.inverse
example (G : Graph X Y) (S : Set X) : ZFCSet.Subsets Y := G.image S
example (G : Graph X Y) (T : Set Y) : ZFCSet.Subsets X := G.preimage T
example (G : Graph X Y) (x : X) : ZFCSet.Subsets Y := G.sectionAt x
example (G : Graph X Y) (y : Y) : ZFCSet.Subsets X := G.fiber y
example (G : Graph X Y) : ZFCSet.Subsets (X × X) := G.inverse.comp G
example (S : Set X) : Relation.id S = Graph.diagonal S := by rfl
example (R : Relation X Y) (S : Set X) (T : Set Y) :
    R.BijectiveOn S T = (R.IsFunctionGraph S T ∧ R.SurjectiveOn T ∧ R.Injective) := by rfl

example (R : Relation X Y) (S : Set X) (T : Set Y) (h : R.IsFunctionGraph S T) :
    R ⊆ S ×ˢ T ∧ R.TotalOn S ∧ R.SingleValued := ⟨h.bounded, h.total, h.singleValued⟩
example (R : Relation X Y) (T : Set Y) :
    R.SurjectiveOn T = (∀ y : Y, y ∈ T → ∃ x : X, (x, y) ∈ R) := by rfl

-- Evaluate through the selected set model's public membership law.
example (P : X × Y → Prop) (x : X) (y : Y) :
    Relation.toPredicate (Graph.ofPredicate P) x y ↔ P (x, y) := by
    exact Set.mem_setOf_iff (p := P) (x := (x, y))

example (R : X → Y → Prop) (p : X × Y) :
    Graph.toPredicate (Relation.ofPredicate R) p ↔ R p.1 p.2 := by
    exact Set.mem_setOf_iff (p := Function.uncurry R) (x := p)

end ZFC
