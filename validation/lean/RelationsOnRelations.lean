import Aim.SetTheory.SetTheoryAggregator
import Aim.Relations.Relation.Interface.RelationsOnRelations
import Aim.Relations.Relation.Interface.RelationAlgebra

/-!
# Relations as elements and as operands

Run `lake env lean validation/lean/RelationsOnRelations.lean`.
These examples import the new definitions without their theorem exercises.
-/

open Aim
open scoped Aim

section Typed

private def R : Relation Nat Nat := {(0, 1)}
private def S : Relation Nat Nat := {(1, 2)}

-- These tests exercise the interface without importing the theorem exercises.
example : Prop := R.ConnectedOn {0, 1}
example : Prop := R.StronglyConnectedOn R.field
example : Prop := R.IsStrictTotalOrderOn R.field
example : Prop := (Relation.inclusion Nat Nat).IsPartialOrderOn Set.univ

example : Collection (Nat × Nat) := Relation.between {0} {1}
example : R ∈ Relation.between {0} {1} := by
    intro p hp
    have he : p = (0, 1) := Set.mem_singleton_iff.mp hp
    subst p
    exact Set.mem_prod_iff.mpr ⟨rfl, rfl⟩

-- The entries of the outer pair are themselves sets of pairs.
example : (R, R ∪ S) ∈ Relation.inclusion Nat Nat := by
    intro p hp
    exact Set.mem_union_iff.mpr (Or.inl hp)

example : (R, S) ∉ Relation.inclusion Nat Nat := by
    intro h
    have he : (0, 1) = (1, 2) := Set.mem_singleton_iff.mp (h (show (0, 1) ∈ R by rfl))
    exact Nat.zero_ne_one (congrArg Prod.fst he)

-- The same input 0 can occur with different outputs.
example : (R, ({(0, 2)} : Relation Nat Nat)) ∈ Relation.sameDomain Nat Nat := by
    change R.domain = ({(0, 2)} : Relation Nat Nat).domain
    apply Set.ext
    intro x
    constructor
    ·
        rintro ⟨y, hy⟩
        have he : (x, y) = (0, 1) := Set.mem_singleton_iff.mp hy
        have hx : x = 0 := congrArg Prod.fst he
        exact ⟨2, Set.mem_singleton_iff.mpr (Prod.ext hx rfl)⟩
    ·
        rintro ⟨y, hy⟩
        have he : (x, y) = (0, 2) := Set.mem_singleton_iff.mp hy
        have hx : x = 0 := congrArg Prod.fst he
        exact ⟨1, Set.mem_singleton_iff.mpr (Prod.ext hx rfl)⟩
example : (R, S) ∈ Relation.sameRange Nat Nat ↔ R.range = S.range := by rfl
example : (R, S) ∈ Relation.sameSymmetricClosure Nat ↔
    R.symmetricClosure = S.symmetricClosure := by rfl
example : (1, 0) ∈ R.symmetricClosure := by
    exact Set.mem_union_iff.mpr (Or.inr rfl)

-- Read the operations directly from the tuples. The right argument goes first.
example : (Relation.pointedSetData Nat).2 = (∅ : Relation Nat Nat) := by rfl
example : (0, 2) ∈ (Relation.magmaData Nat).2 S R := by
    exact ⟨1, rfl, rfl⟩
example :
    let (_, unit, _) := Relation.monoidData Nat
    (2, 2) ∈ unit := by
    exact ⟨Set.mem_univ, rfl⟩
example :
    let (_, _, top, _, _, _) := Relation.booleanAlgebraData Nat
    (0, 1) ∈ top := Set.mem_univ
example :
    let (_, _, _, _, _, _, _, _, inverse) := Relation.relationAlgebraData Nat
    (1, 0) ∈ inverse R := by rfl

end Typed

noncomputable section ZFC

open scoped Aim.ZFCSet

variable (A B : ZFCSet)
local notation "X" => ZFCSet.Members A
local notation "Y" => ZFCSet.Members B

example (S : Set X) (T : Set Y) : ZFCSet.Subsets (Relation X Y) :=
    Relation.between S T
example : ZFCSet.Subsets (Relation X Y × Relation X Y) := Relation.inclusion X Y
example : ZFCSet.Subsets (Relation X Y × Relation X Y) := Relation.sameDomain X Y
example : ZFCSet.Subsets (Relation X Y × Relation X Y) := Relation.sameRange X Y
example : ZFCSet.Subsets (Relation X X × Relation X X) := Relation.sameSymmetricClosure X
example (R S : Relation X X) : ZFCSet.Subsets (X × X) := (Relation.magmaData X).2 S R
example (R : Relation X X) : ZFCSet.Subsets X := R.field
example (R : Relation X X) : Prop := R.IsPartialEquivalenceOn R.field
example (R : Relation X X) : Prop := R.RightEuclidean ∧ Relation.LeftEuclidean R.inverse

end ZFC
