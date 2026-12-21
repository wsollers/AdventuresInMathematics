import Aim.SetTheory.Constructions.ZFCSet.ZFCSet
import Aim.SetTheory.OrderedPairInterface

/-! # Ordered pairs of ZFC objects

The code of a pair is {{a}, {a, b}}. All the sets used here are objects
of the axiomatic construction, including the two inner pairs.
-/

namespace Aim.ZFCSet

noncomputable def orderedPair (a b : ZFCSet) : ZFCSet :=
  pair (pair a a) (pair a b)

private theorem pair_members {a b c d : ZFCSet} (h : pair a b = pair c d) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  constructor
  · rw [← mem_pair, ← h, mem_pair]
    exact Or.inl rfl
  · rw [← mem_pair, ← h, mem_pair]
    exact Or.inr rfl

private theorem components {a b c d : ZFCSet} (h : orderedPair a b = orderedPair c d) :
    a = c ∧ (b = c ∨ b = d) := by
  have hsecond := (pair_members h).2
  constructor
  · -- The singleton of c contains a, whichever inner pair it equals.
    rcases (pair_members h.symm).1 with heq | heq
    · exact (pair_members heq.symm).1.elim id id
    · exact (pair_members heq.symm).1.elim id id
  · -- The pair containing b is either the singleton of c or the pair of c and d.
    rcases hsecond with heq | heq
    · exact Or.inl ((pair_members heq).2.elim id id)
    · exact (pair_members heq).2

noncomputable instance : OrderedPairInterface ZFCSet ZFCSet ZFCSet where
  pair := orderedPair
  pair_eq_pair_iff := by
    intro a c b d
    constructor
    · intro h
      obtain ⟨hac, hb⟩ := components h
      obtain ⟨_, hd⟩ := components h.symm
      exact ⟨hac, by grind only⟩
    · rintro ⟨rfl, rfl⟩
      rfl

end Aim.ZFCSet
