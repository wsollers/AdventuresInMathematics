import Aim.SetTheory.Theorems.Complement
import Aim.Common.Tactics
/-!
# Symmetric difference

Statements are exercises for the learner, ordered by dependency. The
membership lemma `mem_symmDiff_iff` is in `Theorems/Membership.lean`.

`S ∆ T` holds the elements belonging to exactly one of `S` and `T`. Enderton
(*Elements of Set Theory*, chapter 2, exercise 15, p. 32) and Halmos (*Naive
Set Theory*, section 5, p. 18) write it `A + B` and define it as
`(A - B) ∪ (B - A)`.

The name "Boolean sum" is earned by the laws below. Symmetric difference is
commutative and associative, the empty set is its identity, and every set is
its own inverse. Intersection distributes over it. So the sets of elements of
`X` form a commutative ring, with `∆` as addition and `∩` as multiplication.
-/

namespace Aim
namespace Set

universe u

variable {X : Type u} [SetModel X]

/-- Symmetric difference is the union of the two differences. -/
theorem symmDiff_eq_sdiff_union_sdiff (S T : Set X) :
    S ∆ T = (S \ T) ∪ (T \ S) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hST
    rw [Set.mem_union_iff]
    rw [mem_sdiff_iff, mem_sdiff_iff] -- i expand these so the definition is obvious. ymmetric difference is defined this way
    rw [mem_symmDiff_iff] at hST
    exact hST
  . --
    intro hST
    rw [Set.mem_union_iff, mem_sdiff_iff, mem_sdiff_iff] at hST
    rw [mem_symmDiff_iff]
    exact hST

/-- Symmetric difference is the union with the intersection removed. -/
theorem symmDiff_eq_union_sdiff_inter (S T : Set X) :
    S ∆ T = (S ∪ T) \ (S ∩ T) := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    rw [mem_symmDiff_iff] at hx
    rcases hx with ⟨hxS, hnxT⟩ | ⟨hxT, hnxS⟩
    · constructor
      · left
        exact hxS
      · intro h
        exact hnxT h.2
    · constructor
      · right
        exact hxT
      · intro h
        exact hnxS h.1
  . --
    intro hx
    rw [mem_sdiff_iff, mem_union_iff, mem_inter_iff] at hx
    rw [mem_symmDiff_iff]
    rcases hx with ⟨hxS | hxT, hn⟩
    · left
      constructor
      · exact hxS
      · intro hxT
        exact hn ⟨hxS, hxT⟩
    · right
      constructor
      · exact hxT
      · intro hxS
        exact hn ⟨hxS, hxT⟩

/-- Symmetric difference lies in the union. -/
theorem symmDiff_subset_union (S T : Set X) :
    S ∆ T ⊆ S ∪ T := by
  rw [Set.subset_def]
  intro x hx
  rw [Set.mem_union_iff]
  rw [mem_symmDiff_iff] at hx
  rcases hx with lhs | rhs
  . --
    left
    exact lhs.1
  . --
    right
    exact rhs.1

/-- Symmetric difference is commutative. -/
theorem symmDiff_comm (S T : Set X) :
    S ∆ T = T ∆ S := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_symmDiff_iff] at hx
    rw [mem_symmDiff_iff]
    rcases hx with lhs | rhs
    . --
      right
      exact lhs
    . --
      left
      exact rhs
  . --
    intro hx
    rw [mem_symmDiff_iff] at hx
    rw [mem_symmDiff_iff]
    rcases hx with lhs | rhs
    . --
      right
      exact lhs
    . --
      left
      exact rhs

/-- Empty is a right identity for symmetric difference. -/
theorem symmDiff_empty (S : Set X) :
    S ∆ ∅ = S := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hx
    rw [mem_symmDiff_iff] at hx
    rcases hx with lhs | rhs
    . --
      exact lhs.1
    . --
      have hcontra := notMem_empty rhs.1
      exact False.elim hcontra
  . --
    intro hx
    rw [mem_symmDiff_iff]
    left
    exact ⟨hx, notMem_empty⟩

/-- Empty is a left identity for symmetric difference. -/
theorem empty_symmDiff (S : Set X) :
    ∅ ∆ S = S := by
  rw [symmDiff_comm, symmDiff_empty]



/-- Every set is its own inverse for symmetric difference. -/
theorem symmDiff_self (S : Set X) :
    S ∆ S = ∅ := by
  apply Set.ext
  intro x
  rw [mem_symmDiff_iff]
  constructor
  . --
    intro hx
    grind only
  . --
    intro hx
    left
    have hcontra := notMem_empty hx
    exact False.elim hcontra

/-- Symmetric difference with universal is the complement. -/
theorem symmDiff_univ (S : Set X) :
    S ∆ univ = Sᶜ := by
  apply Set.ext
  intro x
  rw [mem_symmDiff_iff]
  rw [mem_compl_iff]
  constructor
  . --
    intro hx
    rcases hx with lhs | rhs
    . --
      have hcontra := lhs.2 mem_univ
      exact False.elim hcontra
    . --
      exact rhs.2
  . --
    intro hx
    right
    exact ⟨mem_univ, hx⟩

/-- Universal symmetric difference a set is the complement. -/
theorem univ_symmDiff (S : Set X) :
    univ ∆ S = Sᶜ := by
    rw [symmDiff_comm, symmDiff_univ]

/-- A set and its complement have universal symmetric difference (classical). -/
theorem symmDiff_compl_self (S : Set X) :
    S ∆ Sᶜ = univ := by
  apply Set.ext
  intro x
  rw [mem_symmDiff_iff]
  rw [mem_compl_iff]
  constructor
  . --
    intro hx
    exact mem_univ
  . --
    intro hx
    simp only [Classical.not_not, and_self]
    exact Classical.em _

/-- Complementing both sets leaves the symmetric difference unchanged (classical). -/
theorem compl_symmDiff_compl (S T : Set X) :
    Sᶜ ∆ Tᶜ = S ∆ T := by
  apply Set.ext
  intro x
  rw [mem_symmDiff_iff, mem_compl_iff, mem_symmDiff_iff, mem_compl_iff]
  simp only [Classical.not_not]
  constructor
  . --
    intro hx
    grind only
  . --
    intro hx
    grind only

/-- Intersection distributes over symmetric difference on the left. -/
theorem inter_symmDiff_distrib_left (S T U : Set X) :
    S ∩ (T ∆ U) = (S ∩ T) ∆ (S ∩ U) := by
  apply Set.ext
  intro x
  simp only [mem_inter_iff, mem_symmDiff_iff]
  constructor
  . --
    intro hx
    grind only
  . --
    intro hx
    grind only


/-- Intersection distributes over symmetric difference on the right. -/
theorem inter_symmDiff_distrib_right (S T U : Set X) :
    (S ∆ T) ∩ U = (S ∩ U) ∆ (T ∩ U) := by
  rw [Set.inter_comm, inter_symmDiff_distrib_left,
      Set.inter_comm U S, Set.inter_comm U T]

/-- Symmetric difference is associative (classical). -/
theorem symmDiff_assoc (S T U : Set X) :
    (S ∆ T) ∆ U = S ∆ (T ∆ U) := by
  apply Set.ext
  intro x
  by_cases hT : x ∈ T <;>
    simp [mem_symmDiff_iff, hT, and_comm, or_comm]


/-- Two sets have empty symmetric difference exactly when they are equal (classical). -/
theorem symmDiff_eq_empty_iff {S T : Set X} :
    S ∆ T = ∅ ↔ S = T := by
  constructor
  . --
    intro hx
    apply Set.ext
    intro x
    have hn := notMem_empty (x := x)
    rw [← hx, mem_symmDiff_iff] at hn
    push_neg at hn
    have hans := Iff.intro hn.1 hn.2
    exact hans
  . --
    intro hx
    rw [hx, symmDiff_self]

/-- Taking the symmetric difference with `S` twice returns the set (classical). -/
theorem symmDiff_symmDiff_cancel_left (S T : Set X) :
    S ∆ (S ∆ T) = T := by
  rw [←symmDiff_assoc]
  rw [symmDiff_self]
  rw [symmDiff_comm]
  rw [symmDiff_empty]

/-- The triangle inclusion: a difference between `S` and `U` shows up between
`S` and `T` or between `T` and `U` (classical). -/
theorem symmDiff_subset_symmDiff_union_symmDiff (S T U : Set X) :
    S ∆ U ⊆ (S ∆ T) ∪ (T ∆ U) := by
  have h := symmDiff_subset_union (S ∆ T) (T ∆ U)
  rw [symmDiff_assoc] at h
  rw [symmDiff_symmDiff_cancel_left] at h
  exact h

end Set
end Aim
