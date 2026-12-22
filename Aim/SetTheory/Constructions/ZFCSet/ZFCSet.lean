/-!
# The ZFC set

The axiomatic construction is in progress (SET-002). The bounded model
selects subsets of an ambient set inside a section with
`open scoped Aim.ZFCSet`. The default elsewhere remains the typed set.
Other subjects import the public set files.

The axioms are in `namespace Aim.ZFCSet`, so their short names (`Union`,
`Pairing`, `Separation`) do not hide Lean's names or those of another
construction in `namespace Aim`.

The certificate against the set contract is in `Satisfies/SetInterface.lean`.
The design is in `architecture/set-interfaces.md`. The private natural-number
definitions below are documentation placeholders, not ZFC axioms.
-/

namespace Aim

universe u

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : ZFCSet) : Prop

  instance : Membership ZFCSet ZFCSet where
    mem := fun A x => Mem x A

  example (a A : ZFCSet) (h : a ∈ A) : a ∈ A := by
    exact h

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
noncomputable def pair (A B : ZFCSet) : ZFCSet :=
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
axiom Separation (φ : Predicate) (A : ZFCSet) :
  ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ x ∈ A ∧ φ x

example (A : ZFCSet) :
    ∃ B : ZFCSet, ∀ x : ZFCSet,
      x ∈ B ↔ x ∈ A ∧ x ∉ x := by
  exact Separation isNotSelfMember A

/-- 7. Infinity.
There exists a set I such that ∅ belongs to I and, for every a in I,
the successor a ∪ {a} also belongs to I. -/
axiom Infinity : ∃ I : ZFCSet, ∅ ∈ I ∧ ∀ a : ZFCSet, a ∈ I → ⋃ {a, {a, a}} ∈ I

/-- The singleton `{a}`, defined to be the pair `{a, a}` (Enderton, p. 19). -/
noncomputable def singleton (a : ZFCSet) : ZFCSet :=
  {a, a}

/-- The notation `{a}` for a `ZFCSet` denotes `ZFCSet.singleton a`. -/
noncomputable instance : Singleton ZFCSet ZFCSet where
  singleton := ZFCSet.singleton

/-- The successor of a set: `a⁺ = a ∪ {a}` (Enderton, p. 68). The singleton
`{a}` is the pair `{a, a}`, and the union of two sets is the union of
their pair. -/
noncomputable def succ (a : ZFCSet) : ZFCSet :=
  ⋃ {a, {a, a}}

local postfix:max "⁺" => ZFCSet.succ

/-- 8. Replacement schema.
For each first-order formula φ(x, y, p₁, …, pₖ) in the language of set
theory, the following is an axiom. Let A be any set and fix any set
parameters p₁, …, pₖ. Suppose that for every x in A there is at most one
y for which φ(x, y, p₁, …, pₖ) holds. Then there exists a set B such that
y belongs to B if and only if φ(x, y, p₁, …, pₖ) holds for some x in A.
The variable B does not occur in φ. -/
private def zfcReplacementNote : Nat := 0

/-- 9. Regularity (Foundation).
Every nonempty set A has a member m such that no element of m belongs
to A. -/
private def zfcRegularityNote : Nat := 0

/-- 10. Choice.
For every set R of ordered pairs, there exists a function F with the same
domain as R such that the graph of F is a subset of R. Thus for each x
in the domain of R, the ordered pair (x, F(x)) belongs to R. -/
private def zfcChoiceNote : Nat := 0






set_option pp.universes true

#print ZFCSet
#check ZFCSet.Mem
#check ZFCSet.instMembership
#check Pairing
#check ZFCSet.pair

#print axioms Classical.choose
#print axioms Classical.choose_spec
#print axioms ZFCSet.pair

end ZFCSet
end Aim
