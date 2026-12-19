/- Every Lean line of the part "The First Axioms: Extensionality and the
Empty Set" of "Set Theory Notes", with checks. Mirrors
Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean as of 17 December 2026. -/
namespace Aim

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : ZFCSet) : Prop

  instance : Membership ZFCSet ZFCSet where
    mem := fun A x => Mem x A

end ZFCSet

axiom Extensionality (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B

example (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B := by
  intro h
  exact Extensionality A B h

axiom EmptySet : ZFCSet

axiom emptySetNoMembers (x : ZFCSet) : ¬ x ∈ EmptySet

noncomputable instance : EmptyCollection ZFCSet where
  emptyCollection := EmptySet

example (A : ZFCSet) : A ∉ EmptySet := by
  intro h
  have hcontra := emptySetNoMembers A
  contradiction

example (A : ZFCSet) : ∀ x : ZFCSet, x ∈ EmptySet → x ∈ A := by
  intro x hx
  exact False.elim (emptySetNoMembers x hx)

-- checks behind statements made in the notes
example : (∅ : ZFCSet) = EmptySet := rfl
example (x : ZFCSet) : x ∉ (∅ : ZFCSet) := emptySetNoMembers x
example (A B : ZFCSet) (h : A = B) : ∀ x : ZFCSet, x ∈ A ↔ x ∈ B := by
  intro x
  rw [h]
example (P : Prop) : (¬ P) = (P → False) := rfl
example (x A : ZFCSet) : (x ∉ A) = ¬ (x ∈ A) := rfl

end Aim

#check @Aim.Extensionality
#check @Aim.EmptySet
#check @Aim.emptySetNoMembers
