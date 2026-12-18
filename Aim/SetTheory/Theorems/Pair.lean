import Aim.Common.Common
import Aim.SetTheory.Theorems.Membership
import Aim.SetTheory.Pair

/-!
# Pairs

Statements are exercises for the learner, ordered by dependency.

Throughout, `X` is a type and `a`, `b`, `c`, `d` and `x` are elements of `X`.

The last theorem is what the Kuratowski pair rests on; see
`Constructions/KuratowskiPair/KuratowskiPair.lean`.

Source: Feferman, *The Number Systems*, Exercise Group 2.3, exercise 1(a),
p. 53.
-/

namespace Aim
namespace Set

universe u

/-- An element belongs to the pair of `a` and `b` exactly when it is `a` or
it is `b`. -/
theorem mem_pair_iff {X : Type u} {a b x : X} :
    x ∈ pair a b ↔ x = a ∨ x = b := by
  constructor
  . --
    intro hpair
    exact Or.symm (Or.symm hpair)
  . --
    intro hx
    exact hx

/-- A pair has no order. -/
theorem pair_comm {X : Type u} (a b : X) :
    pair a b = pair b a := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hpair
    exact Or.symm (hpair)
  . --
    intro hpair
    exact Or.symm (hpair)

/-- If two pairs are equal, each element of the first pair is
equal to an element of the second pair. -/
lemma pair_members_of_eq {X : Type u} {a b c d : X}
    (h : pair a b = pair c d) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  constructor
  · rw [← mem_pair_iff, ← h, mem_pair_iff]
    exact Or.inl rfl
  · rw [← mem_pair_iff, ← h, mem_pair_iff]
    exact Or.inr rfl

 /-- Two pairs are equal exactly when their elements match in one order or
in the other. The elements need not be distinct. -/
theorem pair_eq_pair_iff {X : Type u} {a b c d : X} :
    pair a b = pair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · -- (⇒)
    intro hpair
    obtain ⟨ha, hb⟩ := pair_members_of_eq hpair
    obtain ⟨hc, hd⟩ := pair_members_of_eq hpair.symm
    grind only
  · -- (⇐)
    intro hmatch
    rcases hmatch with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · rw [hac, hbd]
    · rw [had, hbc]
      exact pair_comm d c

end Set
end Aim
