import Aim.Relations.Relation.Theorems.Relation
import Aim.SetTheory.Collection
import Aim.SetTheory.Theorems.Pair
import Aim.SetTheory.Constructions.LeanPair.Satisfies.OrderedPairInterface
import Aim.SetTheory.Constructions.KuratowskiPair.Satisfies.OrderedPairInterface

/-! Notation checks for the product of two sets and for relations: what
`×ˢ` denotes and how it binds, that a relation is a set so the set
operations apply to it, and that `R.domain` and `R.range` are sets of the
right types. These check syntax against definitions, not learner theorem
exercises. -/

open scoped Aim

universe u v

-- ## The product of two sets

example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y) :
    A ×ˢ B = Aim.Set.prod A B := by
    rfl

-- `×ˢ` binds tighter than `∩` and `∪`.
example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y)
    (R : Aim.Relation X Y) :
    (A ×ˢ B ∩ R) = ((A ×ˢ B) ∩ R) := by
    rfl

example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y)
    (R : Aim.Relation X Y) :
    (R ∪ A ×ˢ B) = (R ∪ (A ×ˢ B)) := by
    rfl

-- `∈` and `⊆` take the whole product.
example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y) (x : X) (y : Y) :
    ((x, y) ∈ A ×ˢ B) = ((x, y) ∈ (A ×ˢ B)) := by
    rfl

example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y)
    (R : Aim.Relation X Y) :
    (R ⊆ A ×ˢ B) = (R ⊆ (A ×ˢ B)) := by
    rfl

-- The two sets may have elements of different types.
example (A : Aim.Set Nat) (B : Aim.Set Bool) : Aim.Set (Nat × Bool) :=
    A ×ˢ B

section Display

variable {X Y : Type} (A : Aim.Set X) (B : Aim.Set Y)

/-- info: A ×ˢ B : Aim.Set (X × Y) -/
#guard_msgs in
#check A ×ˢ B

end Display

-- ## A relation is a set

example {X : Type u} {Y : Type v} (R Q : Aim.Relation X Y) : Aim.Relation X Y :=
    R ∪ Q

example {X : Type u} {Y : Type v} (R Q : Aim.Relation X Y) : Aim.Relation X Y :=
    R ∩ Q

example {X : Type u} {Y : Type v} (C : Aim.Collection (X × Y)) : Aim.Relation X Y :=
    ⋂₀ C

-- A set theorem applies to relations as stated.
example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) : R ⊆ R :=
    Aim.Set.subset_refl R

-- ## The inverse

-- The inverse exchanges the two types.
example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) : Aim.Relation Y X :=
    R.inverse

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) :
    R.inverse = {p | (p.2, p.1) ∈ R} := by
    rfl

-- The inverse is a relation, so it is a set and has a domain and a range.
example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) : Aim.Set Y :=
    R.inverse.domain

-- A product of two sets is a relation.
example {X : Type u} {Y : Type v} (A : Aim.Set X) (B : Aim.Set Y) : Aim.Relation X Y :=
    A ×ˢ B

-- ## Domain and range

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) : Aim.Set X :=
    R.domain

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) : Aim.Set Y :=
    R.range

example {X : Type u} {Y : Type v} (R : Aim.Relation X Y) :
    R.domain = Aim.Graph.domain R := by
    rfl

-- ## Pairs

-- A pair is the set `{a, b}`, and a Kuratowski pair is `{{a}, {a, b}}`.
example {X : Type u} (a b : X) : Aim.Set.pair a b = ({a, b} : Aim.Set X) := by
    rfl

example {X : Type u} (a b : X) :
    Aim.Set.kuratowskiPair a b = ({{a}, {a, b}} : Aim.Collection X) := by
    rfl

-- A Kuratowski pair is the pair of the sets `{a}` and `{a, b}`.
example {X : Type u} (a b : X) :
    Aim.Set.kuratowskiPair a b = Aim.Set.pair ({a} : Aim.Set X) (Aim.Set.pair a b) := by
    rfl

-- Both are abbreviations, so the membership lemma for `insert` applies as stated.
example {X : Type u} (a b x : X) (h : x ∈ Aim.Set.pair a b) : x = a ∨ x ∈ ({b} : Aim.Set X) :=
    Aim.Set.mem_insert_iff.mp h

-- Lean's ordered pair allows terms of different types; the Kuratowski pair does not.
example : Nat × Bool :=
    (0, true)

-- ## The ordered pair contract

-- Lean's ordered pair is a construction: its pairing is `(a, b)`.
example {X : Type u} {Y : Type v} (a : X) (b : Y) :
    (Aim.OrderedPairInterface.pair a b : X × Y) = (a, b) := by
    rfl

-- The Kuratowski pair is a construction: its pairing is `{{a}, {a, b}}`.
example {X : Type u} (a b : X) :
    Aim.OrderedPairInterface.pair (P := Aim.Collection X) a b = Aim.Set.kuratowskiPair a b := by
    rfl

-- A statement proved from the contract alone holds for every construction.
example {X : Type u} {P : Type v} [Aim.OrderedPairInterface X X P] {a b : X} (h : a ≠ b) :
    (Aim.OrderedPairInterface.pair a b : P) ≠ Aim.OrderedPairInterface.pair b a := by
    intro e
    exact h (Aim.OrderedPairInterface.pair_eq_pair_iff.mp e).1
