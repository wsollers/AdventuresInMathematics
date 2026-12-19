/- Every Lean line of the part "The Pairing Axiom and the Pair {A, B}" of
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

example (x A B : ZFCSet) :
    x ∈ ({A, B} : ZFCSet) ↔ x = A ∨ x = B := by
  -- Given A, B make Pair
  have hpair := Pairing A B
  exact mem_pair x A B

-- checks behind statements made in the notes
example (A B : ZFCSet) : ZFCSet.pair A B = Classical.choose (Pairing A B) := rfl
example (A B : ZFCSet) : A ∈ ({A, B} : ZFCSet) := by simp
example (A B C : ZFCSet) (hC : ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B) :
    C = {A, B} := by
  apply Extensionality
  intro x
  rw [hC, mem_pair]

set_option pp.universes true

#print ZFCSet
#check ZFCSet.Mem
#check ZFCSet.instMembership
#check Pairing
#check ZFCSet.pair

#print axioms Classical.choose
#print axioms Classical.choose_spec
#print axioms ZFCSet.pair

end Aim
