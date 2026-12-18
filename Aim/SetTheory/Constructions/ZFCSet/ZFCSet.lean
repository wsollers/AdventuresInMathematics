import Aim.SetTheory.UnaryUnion

/-!
# The ZFC set

Scaffold for the axiomatic construction of sets by the Zermelo–Fraenkel axioms
with Choice. The primitives, the axioms and the theorems of ZFC go here when
that development starts (SET-002).

This construction sits beside the typed set and never replaces `Aim.Set`.
Other subjects import `Aim/SetTheory/`, never this file.

The certificate against the set contract is in `Satisfies/SetInterface.lean`.
The design is in `architecture/set-interfaces.md`. The private natural-number
definitions below are documentation placeholders, not ZFC axioms.
-/

namespace Aim

universe u

axiom ZFCSet : Type u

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
For any sets a and b, there exists a set whose elements are exactly those
sets x such that x = a or x = b. We denote this set by {a, b}.
Taking b = a gives the singleton {a}. -/
axiom Pairing (A B : ZFCSet) : (∃ C : ZFCSet, ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B)


/-- 4. Union.
For every set A, there exists a set ⋃ A such that x belongs to ⋃ A if and
only if there is some B in A such that x belongs to B. In particular,
the binary union a ∪ b is the union of the pair {a, b}. -/
axiom Union (A : ZFCSet.{u}) :
    ∃ C : ZFCSet.{u}, ∀ x : ZFCSet.{u}, x ∈ C ↔
      ∃ B : ZFCSet.{u}, B ∈ A ∧ x ∈ B

/-- A chosen set containing exactly the elements of the members of `A`. -/
noncomputable def bigUnion (A : ZFCSet.{u}) : ZFCSet.{u} :=
  Classical.choose (Union A)

noncomputable instance : UnaryUnion ZFCSet.{u} where
  unaryUnion := bigUnion

theorem mem_bigUnion_iff (A x : ZFCSet.{u}) :
    x ∈ ⋃ A ↔ ∃ B : ZFCSet.{u}, B ∈ A ∧ x ∈ B := by
  exact Classical.choose_spec (Union A) x

example (A x : ZFCSet.{u}) :
    x ∈ ⋃ A ↔ ∃ B : ZFCSet.{u}, B ∈ A ∧ x ∈ B := by
  exact mem_bigUnion_iff A x

/-- 5. Power set.
For every set A, there exists a set whose elements are exactly the subsets
of A. Here x is a subset of A if every element of x belongs to A. -/
private def zfcPowerSetNote : Nat := 0

/-- 6. Subset schema (Separation).
For each first-order formula φ(x, p₁, …, pₖ) in the language of set theory,
the following is an axiom. For every set A and all set parameters p₁, …, pₖ,
there exists a set B such that x belongs to B if and only if x belongs to A
and φ(x, p₁, …, pₖ) holds. The variable B does not occur in φ. -/
private def zfcSeparationNote : Nat := 0

/-- 7. Infinity.
There exists a set I such that ∅ belongs to I and, for every a in I,
the successor a ∪ {a} also belongs to I. -/
private def zfcInfinityNote : Nat := 0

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

end Aim
