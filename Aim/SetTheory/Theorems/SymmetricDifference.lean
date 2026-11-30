import Aim.SetTheory.Theorems.Complement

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

/-- Symmetric difference is the union of the two differences. -/
theorem symmDiff_eq_sdiff_union_sdiff {X : Type u} (S T : Set X) :
    S ∆ T = (S \ T) ∪ (T \ S) := by
  sorry

/-- Symmetric difference is the union with the intersection removed. -/
theorem symmDiff_eq_union_sdiff_inter {X : Type u} (S T : Set X) :
    S ∆ T = (S ∪ T) \ (S ∩ T) := by
  sorry

/-- Symmetric difference lies in the union. -/
theorem symmDiff_subset_union {X : Type u} (S T : Set X) :
    S ∆ T ⊆ S ∪ T := by
  sorry

/-- Symmetric difference is commutative. -/
theorem symmDiff_comm {X : Type u} (S T : Set X) :
    S ∆ T = T ∆ S := by
  sorry

/-- Empty is a right identity for symmetric difference. -/
theorem symmDiff_empty {X : Type u} (S : Set X) :
    S ∆ ∅ = S := by
  sorry

/-- Empty is a left identity for symmetric difference. -/
theorem empty_symmDiff {X : Type u} (S : Set X) :
    ∅ ∆ S = S := by
  sorry

/-- Every set is its own inverse for symmetric difference. -/
theorem symmDiff_self {X : Type u} (S : Set X) :
    S ∆ S = ∅ := by
  sorry

/-- Symmetric difference with universal is the complement. -/
theorem symmDiff_univ {X : Type u} (S : Set X) :
    S ∆ univ = Sᶜ := by
  sorry

/-- Universal symmetric difference a set is the complement. -/
theorem univ_symmDiff {X : Type u} (S : Set X) :
    univ ∆ S = Sᶜ := by
  sorry

/-- A set and its complement have universal symmetric difference (classical). -/
theorem symmDiff_compl_self {X : Type u} (S : Set X) :
    S ∆ Sᶜ = univ := by
  sorry

/-- Complementing both sets leaves the symmetric difference unchanged (classical). -/
theorem compl_symmDiff_compl {X : Type u} (S T : Set X) :
    Sᶜ ∆ Tᶜ = S ∆ T := by
  sorry

/-- Intersection distributes over symmetric difference on the left. -/
theorem inter_symmDiff_distrib_left {X : Type u} (S T U : Set X) :
    S ∩ (T ∆ U) = (S ∩ T) ∆ (S ∩ U) := by
  sorry

/-- Intersection distributes over symmetric difference on the right. -/
theorem inter_symmDiff_distrib_right {X : Type u} (S T U : Set X) :
    (S ∆ T) ∩ U = (S ∩ U) ∆ (T ∩ U) := by
  sorry

/-- Symmetric difference is associative (classical). -/
theorem symmDiff_assoc {X : Type u} (S T U : Set X) :
    (S ∆ T) ∆ U = S ∆ (T ∆ U) := by
  sorry

/-- Two sets have empty symmetric difference exactly when they are equal (classical). -/
theorem symmDiff_eq_empty_iff {X : Type u} {S T : Set X} :
    S ∆ T = ∅ ↔ S = T := by
  sorry

/-- Taking the symmetric difference with `S` twice returns the set (classical). -/
theorem symmDiff_symmDiff_cancel_left {X : Type u} (S T : Set X) :
    S ∆ (S ∆ T) = T := by
  sorry

/-- The triangle inclusion: a difference between `S` and `U` shows up between
`S` and `T` or between `T` and `U` (classical). -/
theorem symmDiff_subset_symmDiff_union_symmDiff {X : Type u} (S T U : Set X) :
    S ∆ U ⊆ (S ∆ T) ∪ (T ∆ U) := by
  sorry

end Set
end Aim
