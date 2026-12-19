/- Every Lean line of the part "The Power Set Axiom" of "Set Theory Notes", with
checks. Mirrors Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean as of 18 December 2026;
the line `axiom Powerset` is broken in two, as in the notes. -/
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

axiom Powerset :
    ∀ A : ZFCSet, ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A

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


/- Checks. Not shown in the notes. -/

-- the symbol unfolds to the definition
example (A B : ZFCSet) : A ⊆ B ↔ ∀ s : ZFCSet, s ∈ A → s ∈ B := Iff.rfl

-- member and subset differ: ∅ ⊆ ∅ but ∅ ∉ ∅ (Enderton p. 4)
example : EmptySet ⊆ EmptySet := fun _ h => h
example : EmptySet ∉ EmptySet := emptySetNoMembers EmptySet

-- a power set is never empty: it has ∅ and A
example (A P : ZFCSet) (hP : ∀ x : ZFCSet, x ∈ P ↔ x ⊆ A) : EmptySet ∈ P ∧ A ∈ P := by
  constructor
  · rw [hP]
    intro x hx
    exact False.elim (emptySetNoMembers x hx)
  · rw [hP]
    intro x hx
    exact hx

-- the power set of ∅ has exactly one member, ∅
example (P : ZFCSet) (hP : ∀ x : ZFCSet, x ∈ P ↔ x ⊆ EmptySet) (x : ZFCSet) :
    x ∈ P ↔ x = EmptySet := by
  rw [hP]
  constructor
  · intro h
    apply Extensionality
    intro t
    constructor
    · intro ht
      exact h t ht
    · intro ht
      exact False.elim (emptySetNoMembers t ht)
  · intro h
    rw [h]
    intro t ht
    exact ht

-- two sets with the power set's membership rule are equal
example (A P Q : ZFCSet) (hP : ∀ x : ZFCSet, x ∈ P ↔ x ⊆ A) (hQ : ∀ x : ZFCSet, x ∈ Q ↔ x ⊆ A) :
    P = Q := by
  apply Extensionality
  intro x
  rw [hP, hQ]

-- the goals of his second example after `all_goals rw [hP]; intro x hx`
example (one two : ZFCSet) : ({one, one} : ZFCSet) ⊆ {one, two} := by
  intro x hx
  trace_state
  simp only [mem_pair, or_self] at hx ⊢
  trace_state
  exact Or.inl hx

#print axioms Powerset

end Aim
