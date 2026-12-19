/- Every Lean line of the part "The Subset Axioms: Separation" of "Set Theory Notes",
with checks. Mirrors Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean as of 18 December 2026. -/
namespace Aim

universe u

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : ZFCSet) : Prop

  instance : Membership ZFCSet ZFCSet where
    mem := fun A x => Mem x A

  example (a A : ZFCSet) (h : a ∈ A) : a ∈ A := by
    exact h

end ZFCSet

/- ZFC Axioms -/

/-- 1. Extensionality.
For any sets A and B, if every set x belongs to A if and only if it belongs
to B, then A = B. -/
axiom Extensionality (A B : ZFCSet) : (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B

example (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B := by
  intro h
  exact Extensionality A B h

/-- The empty set has the same type as a zfcset -/
axiom EmptySet : ZFCSet

/-- 2. Empty set.
There exists a set with no elements. By Extensionality it is unique,
and we denote it by ∅. -/
axiom emptySetNoMembers (x : ZFCSet) : ¬ x ∈ EmptySet

/-- The empty-collection notation for `ZFCSet` denotes the axiomatic empty set. -/
noncomputable instance : EmptyCollection ZFCSet where
  emptyCollection := EmptySet

/-- No set belongs to the empty set. -/
example (A : ZFCSet) : A ∉ EmptySet := by
  intro h
  have hcontra := emptySetNoMembers A
  contradiction

/-- The empty set is a subset of every set. -/
example (A : ZFCSet) : ∀ x : ZFCSet, x ∈ EmptySet → x ∈ A := by
  intro x hx
  exact False.elim (emptySetNoMembers x hx)

/-- 3. Pairing.
For any sets A and B, there exists a set whose elements are exactly those
sets x such that X = A or X = B. We denote this set by {A, B}.
Taking b = a gives the singleton {a}. -/
axiom Pairing (A B : ZFCSet) : (∃ C : ZFCSet, ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B)

/-- Notational sugar. -/
noncomputable def ZFCSet.pair (A B : ZFCSet) : ZFCSet :=
  Classical.choose (Pairing A B)

local notation "{" A ", " B "}" => ZFCSet.pair A B

@[simp]
theorem mem_pair (x A B : ZFCSet) :
    x ∈ {A, B} ↔ x = A ∨ x = B := by
  exact Classical.choose_spec (Pairing A B) x

example (x A B : ZFCSet) :
    x ∈ ({A, B} : ZFCSet) ↔ x = A ∨ x = B := by
  -- Given A, B make Pair
  have hpair := Pairing A B
  exact mem_pair x A B

/-- 4. Union.
For every set A, there exists a set ⋃ A such that x belongs to ⋃ A if and
only if there is some B in A such that x belongs to B. In particular,
the binary union a ∪ b is the union of the pair {a, b}. -/

class UnaryUnion (α : Type u) where
  unaryUnion : α → α

scoped prefix:110 "⋃ " => UnaryUnion.unaryUnion

axiom zfcUnaryUnion : UnaryUnion ZFCSet

attribute [instance] zfcUnaryUnion

axiom Union :
    ∀ A : ZFCSet, ∀ x : ZFCSet,
      x ∈ ⋃A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B

example (A x : ZFCSet) :
    x ∈ ⋃ A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B := by
  exact Union A x

/-- 5. Power set.
For every set A, there exists a set whose elements are exactly the subsets
of A. Here x is a subset of A if every element of x belongs to A. -/
instance : HasSubset ZFCSet where
  Subset lhs rhs := ∀ s : ZFCSet, s ∈ lhs → s ∈ rhs

axiom Powerset :  ∀ A : ZFCSet, ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A

example (A : ZFCSet) :
    ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A := by
  exact Powerset A

example (one two : ZFCSet) :
    ∃ P : ZFCSet,
      (∀ x : ZFCSet, x ∈ P ↔ x ⊆ {one, two}) ∧
      EmptySet ∈ P ∧
      {one, one} ∈ P ∧
      {two, two} ∈ P ∧
      {one, two} ∈ P := by
  obtain ⟨P, hP⟩ := Powerset {one, two}
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hP]
    intro x hx
  · exact False.elim (emptySetNoMembers x hx)
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inl hx
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inr hx
  · exact hx


/-- A property of a set. We do not build a full formula with satisfaction like Enderton -/
abbrev Predicate := ZFCSet → Prop

/-- The set is empty. -/
def isEmpty : Predicate :=
  fun x => x = EmptySet

/-- The set is nonempty. -/
def isNonempty : Predicate :=
  fun x => x ≠ EmptySet

/-- The set contains the empty set. -/
def containsEmpty : Predicate :=
  fun x => EmptySet ∈ x

/-- The set belongs to itself. -/
def isSelfMember : Predicate :=
  fun x => x ∈ x

/-- The set does not belong to itself. -/
def isNotSelfMember : Predicate :=
  fun x => x ∉ x

/-- The set is transitive. -/
def isTransitive : Predicate :=
  fun x => ∀ y : ZFCSet, y ∈ x → y ⊆ x


/-- 6. Subset schema (Separation).
For each first-order formula φ(x, p₁, …, pₖ) in the language of set theory,
the following is an axiom. For every set A and all set parameters p₁, …, pₖ,
there exists a set B such that x belongs to B if and only if x belongs to A
and φ(x, p₁, …, pₖ) holds. The variable B does not occur in φ. -/
axiom Separation (property : Predicate) (A : ZFCSet) :
  ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ x ∈ A ∧ property x

example (A : ZFCSet) :
    ∃ B : ZFCSet, ∀ x : ZFCSet,
      x ∈ B ↔ x ∈ A ∧ x ∉ x := by
  exact Separation isNotSelfMember A



-- checks, not shown
example : Predicate = (ZFCSet → Prop) := rfl
example (A : ZFCSet) : isNotSelfMember A ↔ A ∉ A := Iff.rfl
example (A : ZFCSet) : isTransitive A ↔ ∀ y : ZFCSet, y ∈ A → y ⊆ A := Iff.rfl
-- B ⊆ A
example (property : Predicate) (A : ZFCSet) : ∃ B : ZFCSet, B ⊆ A := by
  obtain ⟨B, hB⟩ := Separation property A
  exact ⟨B, fun x hx => ((hB x).mp hx).1⟩
-- a predicate with a parameter: Enderton's intersection and relative complement
example (a c : ZFCSet) : ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ x ∈ c ∧ x ∈ a :=
  Separation (fun x => x ∈ a) c
example (A B : ZFCSet) : ∃ S : ZFCSet, ∀ t : ZFCSet, t ∈ S ↔ t ∈ A ∧ t ∉ B :=
  Separation (fun t => t ∉ B) A
-- Theorem 2A
example (A : ZFCSet) : ∃ B : ZFCSet, B ∉ A := by
  obtain ⟨B, hB⟩ := Separation isNotSelfMember A
  refine ⟨B, fun hBA => ?_⟩
  have h := hB B
  have hn : B ∉ B := fun hBB => (h.mp hBB).2 hBB
  exact hn (h.mpr ⟨hBA, hn⟩)
-- uniqueness
example (property : Predicate) (A B B' : ZFCSet)
    (h : ∀ x : ZFCSet, x ∈ B ↔ x ∈ A ∧ property x) (h' : ∀ x : ZFCSet, x ∈ B' ↔ x ∈ A ∧ property x) :
    B = B' := by
  apply Extensionality
  intro x
  rw [h, h']
-- a definition by `fun` is the same as a definition with an argument
def isEmpty' (x : ZFCSet) : Prop := x = EmptySet
example : isEmpty = isEmpty' := rfl
example (A : ZFCSet) : isEmpty A ↔ A = EmptySet := Iff.rfl
example (A : ZFCSet) : containsEmpty A ↔ EmptySet ∈ A := Iff.rfl
-- the set of all sets would follow from "x = x" with no set to cut from; with a set it is harmless
example (A : ZFCSet) : ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ x ∈ A ∧ x = x :=
  Separation (fun x => x = x) A
#print axioms Separation
set_option pp.universes true in
#check @Separation
end Aim
