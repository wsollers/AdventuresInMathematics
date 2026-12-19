/- Every Lean line of the part "The Union Axiom" of
"Set Theory Notes", with checks. Mirrors
Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean as of 18 December 2026. -/
namespace Aim

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : ZFCSet) : Prop

  instance : Membership ZFCSet ZFCSet where
    mem := fun A x => Mem x A

end ZFCSet

axiom Extensionality (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B

axiom Pairing (A B : ZFCSet) :
    (∃ C : ZFCSet, ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B)

noncomputable def ZFCSet.pair (A B : ZFCSet) : ZFCSet :=
  Classical.choose (Pairing A B)

local notation "{" A ", " B "}" => ZFCSet.pair A B

@[simp]
theorem mem_pair (x A B : ZFCSet) :
    x ∈ {A, B} ↔ x = A ∨ x = B := by
  exact Classical.choose_spec (Pairing A B) x

universe u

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

/- Checks. Not shown in the notes. -/

axiom EmptySet : ZFCSet
axiom emptySetNoMembers (x : ZFCSet) : ¬ x ∈ EmptySet

-- the union of a pair is the binary union (Enderton p. 24)
example (a b x : ZFCSet) : x ∈ ⋃ ({a, b} : ZFCSet) ↔ x ∈ a ∨ x ∈ b := by
  rw [Union]
  constructor
  · intro h
    obtain ⟨B, hB, hx⟩ := h
    rw [mem_pair] at hB
    rcases hB with h1 | h1
    · rw [h1] at hx; exact Or.inl hx
    · rw [h1] at hx; exact Or.inr hx
  · intro h
    rcases h with h | h
    · exact ⟨a, (mem_pair a a b).mpr (Or.inl rfl), h⟩
    · exact ⟨b, (mem_pair b a b).mpr (Or.inr rfl), h⟩

-- the union of {a, a} is a
example (a : ZFCSet) : ⋃ ({a, a} : ZFCSet) = a := by
  apply Extensionality
  intro x
  rw [Union]
  constructor
  · intro h
    obtain ⟨B, hB, hx⟩ := h
    rw [mem_pair] at hB
    rcases hB with h1 | h1 <;> (rw [h1] at hx; exact hx)
  · intro h
    exact ⟨a, (mem_pair a a a).mpr (Or.inl rfl), h⟩

-- the union of the empty set is empty
example : ⋃ EmptySet = EmptySet := by
  apply Extensionality
  intro x
  rw [Union]
  constructor
  · intro h
    obtain ⟨B, hB, _⟩ := h
    exact False.elim (emptySetNoMembers B hB)
  · intro h
    exact False.elim (emptySetNoMembers x h)

-- one level only: a member of A need not be a member of ⋃ A, but its members are
example (A B x : ZFCSet) (hB : B ∈ A) (hx : x ∈ B) : x ∈ ⋃ A := by
  rw [Union]
  exact ⟨B, hB, hx⟩

-- the existence form of Enderton's axiom follows
example (A : ZFCSet) : ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ ∃ b : ZFCSet, b ∈ A ∧ x ∈ b :=
  ⟨⋃ A, fun x => Union A x⟩

#check (⋃ EmptySet : ZFCSet)
#print axioms Union
#check @UnaryUnion.unaryUnion

/- The example of the part, kept here so that every block shown is in this file.
A = {1, 2, 3}
B = {3, 4, 5}
C = {5, 6, 7}
F = {A, B, C}
= {{1, 2, 3}, {3, 4, 5}, {5, 6, 7}}
⋃F = {1, 2, 3, 4, 5, 6, 7}
F
+-------+-------+
A       B       C
/ | \   / | \   / | \
1  2  3 3  4  5 5  6  7
-/

end Aim
