import Aim.Relations.Mappings.Interface.Mapping
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid
import Aim.SetTheory.SetTheoryAggregator

/-!
# Functions, mappings and a monoid tuple

Run `lake env lean validation/lean/FunctionConversions.lean`.
The computation checks use the constructors directly, independently of
the conversion exercises.
-/

open Aim
open scoped Aim

section WholeTypes

local notation "N" => (Set.univ : Set Nat)

private def step : Mapping N N := Mapping.ofLean Nat.succ
private def doubleStep : Function N N := step.comp step

#guard step 4 == 5
#guard doubleStep.toLean 4 == 6
#guard (Mapping.id N) 4 == 4

private abbrev plus : PointedMagmaData := PointedMagmaData.ofTuple ⟨Nat, 0, (· + ·)⟩
#guard plus.distinguishedElement == 0
#guard plus.op 2 3 == 5
#guard plus.mapping (2, 3) == 5

end WholeTypes

example (N : Type) [NaturalNumberAddition N] : Σ X : Type, X × BinaryOperation X :=
    (naturalAdditiveMonoid N).toTuple

section Subsets

private def Positives : Set Nat := {n : Nat | 0 < n}

private def positiveStep : Mapping (Set.univ : Set Nat) Positives :=
    Mapping.ofSubtype fun x => ⟨Nat.succ x.val, Set.mem_setOf_iff.mpr (Nat.succ_pos x.val)⟩

private def predecessor : Mapping Positives (Set.univ : Set Nat) :=
    Mapping.ofSubtype fun x => ⟨Nat.pred x.val, Set.mem_univ⟩

#guard (positiveStep.toSubtype ⟨3, Set.mem_univ⟩).val == 4
#guard (predecessor.comp positiveStep) 3 == 3

private def stepIntoPositives : Mapping (Set.univ : Set Nat) Positives :=
    Mapping.ofMapsTo Nat.succ (fun x _ => Set.mem_setOf_iff.mpr (Nat.succ_pos x))

private def positiveRestriction : Mapping Positives Positives :=
    stepIntoPositives.restrict Positives (fun _ _ => Set.mem_univ)

#guard (positiveRestriction.toFun ⟨3, Set.mem_setOf_iff.mpr (Nat.succ_pos 2)⟩).val == 4
#guard (predecessor.comp stepIntoPositives) 0 == 0

end Subsets

noncomputable section Graphs

variable {X Y : Type} [SetModel X] [SetModel Y] [SetModel (X × Y)]
    {A : Set X} {B : Set Y}

example (f : Mapping A B) : Correspondence X Y := f.toCorrespondence
example (f : Mapping A B) : Graph X Y × Set X × Set Y := f.toTuple
example (G : Graph X Y) (h : G.IsFunctionGraph A B) : Mapping A B := Mapping.ofGraph G h
example (G : Graph X Y) (h : G.IsFunctionGraph A B) : Function A B :=
    Function.ofTuple (G, A, B) h
example (Γ : Correspondence X Y) (h : Γ.IsFunction) : Mapping Γ.source Γ.target :=
    Mapping.ofCorrespondence Γ h

end Graphs

-- Check definitional equality directly, without importing theorem exercises.
section GraphOperations

variable {X Y Z : Type} [SetModel X] [SetModel Y] [SetModel Z]
    [SetModel (X × X)] [SetModel (X × Y)] [SetModel (Y × X)]
    [SetModel (Y × Z)] [SetModel (X × Z)]
    {A S : Set X} {B : Set Y} {C : Set Z}
    (f : Mapping A B) (g : Mapping B C) (h : S ⊆ A) (hb : f.Bijective)
    (u : X → Y) (hu : MapsTo u A B)

#guard_expr f.toCorrespondence.source =~ A
#guard_expr f.toCorrespondence.target =~ B
#guard_expr f.toCorrespondence.graph =~ f.graph
#guard_expr (Mapping.ofLean u).graph =~ graph u
#guard_expr (Mapping.id A).graph =~ Graph.diagonal A
#guard_expr (g.comp f).graph =~ g.graph.comp f.graph
#guard_expr (f.restrict S h).graph =~ f.graph.restrict S
#guard_expr (Mapping.ofMapsTo u hu).graph =~ (graph u).restrict A
#guard_expr f.kernel =~ f.graph.inverse.comp f.graph
#guard_expr (f.inverse hb).graph =~ f.graph.inverse
#guard_expr (Mapping.inverse f hb).graph =~ f.graph.inverse

end GraphOperations

noncomputable section ZFC

open scoped Aim.ZFCSet
variable (A : ZFCSet)
local notation "X" => ZFCSet.Members A

example (S : Set X) : Mapping S S := Mapping.id S
example (f : X → X) : X → X := (Mapping.ofLean f).toLean

end ZFC
