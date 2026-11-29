import Aim.SetTheory.Theorems.Algebra

/-!
# Complements and set duality

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

/-- The complement of empty is universal. -/
theorem compl_empty {X : Type u}  :
    Set.compl (∅ : Set X) = univ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro lhs
    rw [mem_compl_iff] at lhs
    exact mem_univ
  . --
    intro hxu
    rw [mem_compl_iff]
    exact notMem_empty

/-- The complement of universal is empty. -/
theorem compl_univ {X : Type u}  :
    (univ : Set X)ᶜ = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro huc
    rw [mem_compl_iff] at huc
    have hcontradiction := huc mem_univ
    contradiction
  . --
    intro h0
    change False at h0
    contradiction

/-- Complement is an involution (classical). -/
theorem compl_compl {X : Type u} (S : Set X) :
    Set.compl (Set.compl S) = S := by
  apply Set.ext
  intro x
  rw [mem_compl_iff]
  rw [mem_compl_iff]
  constructor
  . --
    intro hdubneg
    rw [Classical.not_not] at hdubneg
    exact hdubneg
  .
    intro hxs
    rw [Classical.not_not]
    exact hxs

/-- De Morgan: complement exchanges union with intersection. -/
theorem compl_union {X : Type u} (S T : Set X) :
    Set.compl (S ∪ T) = Set.compl S ∩ Set.compl T := by
  apply Set.ext
  intro x
  rw [mem_compl_iff]
  rw [mem_inter_iff]
  rw [mem_compl_iff]
  rw [mem_compl_iff]
  constructor
  . --
    intro hsut
    rw [mem_union_iff] at hsut
    rw [not_or] at hsut
    exact hsut
  . --
    intro hnand
    rw [mem_union_iff]
    rw [not_or]
    exact hnand

/-- De Morgan: complement exchanges intersection with union (classical). -/
theorem compl_inter {X : Type u} (S T : Set X) :
    Set.compl (S ∩ T) = Set.compl S ∪ Set.compl T := by
  apply Set.ext
  intro x
  constructor
  . --
    intro lhs
    rw [mem_union_iff]
    rw [mem_compl_iff] at lhs
    rw [mem_inter_iff] at lhs
    rw [mem_compl_iff]
    rw [mem_compl_iff]
    rw [Classical.not_and_iff_not_or_not] at lhs
    exact lhs
  . --
    intro rhs
    rw [mem_union_iff] at rhs
    rw [mem_compl_iff]
    rw [mem_inter_iff]
    rw [mem_compl_iff] at rhs
    rw [mem_compl_iff] at rhs
    intro hand
    rcases hand with ⟨hxS, hxT⟩
    rcases rhs with hnS | hnT
    . have hContra : False := hnS hxS
      cases hContra
    . have hContra : False := hnT hxT
      cases hContra

/-- Complement reverses inclusion. -/
theorem compl_subset_compl {X : Type u} {S T : Set X} (hST : S ⊆ T) :
    Set.compl T ⊆ Set.compl S := by
  rw [subset_def]
  intro x hsc
  rw [mem_compl_iff] at hsc
  rw [mem_compl_iff]
  rw [subset_def] at hST
  have gg := hST x
  have vv : x ∉ T → x ∉ S := mt gg
  exact vv hsc

/-- Complement transfers inclusion to the reversed inclusion (classical). -/
theorem subset_iff_compl_subset_compl {X : Type u} {S T : Set X} :
    S ⊆ T ↔ Set.compl T ⊆ Set.compl S := by
  sorry

/-- Complement reflects equality (classical). -/
theorem compl_eq_compl_iff {X : Type u} {S T : Set X} :
    Set.compl S = Set.compl T ↔ S = T := by
  sorry

/-- A set and its complement have empty intersection. -/
theorem inter_compl_self {X : Type u} (S : Set X) :
    S ∩ Set.compl S = ∅ := by
  sorry

/-- A set and its complement cover the ambient type (classical). -/
theorem union_compl_self {X : Type u} (S : Set X) :
    S ∪ Set.compl S = univ := by
  sorry

/-- Difference is intersection with a complement. -/
theorem sdiff_eq_inter_compl {X : Type u} (S T : Set X) :
    S \ T = S ∩ Set.compl T := by
  sorry

/-- Removing a set from itself leaves empty. -/
theorem sdiff_self {X : Type u} (S : Set X) :
    S \ S = ∅ := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxdiff
    rw [mem_sdiff_iff] at hxdiff
    rw [and_not_self_iff] at hxdiff
    contradiction
  . --
    intro h0
    rw [mem_sdiff_iff]
    rw [and_not_self_iff]
    contradiction


/-- Removing empty leaves a set unchanged. -/
theorem sdiff_empty {X : Type u} (S : Set X) :
    S \ ∅ = S := by
  apply Set.ext
  intro x
  constructor
  . --
    intro hxdiff0
    rw [mem_sdiff_iff] at hxdiff0
    exact hxdiff0.1
  . --
    intro hxS
    rw [mem_sdiff_iff]
    constructor
    . --
      exact hxS
    . --
      apply notMem_empty

/-- Removing a set from empty leaves empty. -/
theorem empty_sdiff {X : Type u} (S : Set X) :
    ∅ \ S = ∅ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  constructor
  . --
    intro lhs
    exact lhs.1
  . --
    intro lhs
    constructor
    . --
      trivial
    . --
      contradiction

/-- Removing universal leaves empty. -/
theorem sdiff_univ {X : Type u} (S : Set X) :
    S \ univ = ∅ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  constructor
  . --
    intro lhs
    have hxns := lhs.1
    have hnu := lhs.2
    exact hnu mem_univ
  . --
    intro hx0
    constructor
    . --
      contradiction
    . --
      intro hnu
      contradiction

/-- Removing a set from universal gives its complement. -/
theorem univ_sdiff {X : Type u} (S : Set X) :
    univ \ S = Set.compl S := by
  sorry

/-- Difference lies in its first set. -/
theorem sdiff_subset {X : Type u} (S T : Set X) :
    S \ T ⊆ S := by
  sorry

/-- Difference preserves inclusion in its first argument and reverses it in the second. -/
theorem sdiff_mono {X : Type u} {S T U V : Set X} (hSU : S ⊆ U) (hVT : V ⊆ T) :
    S \ T ⊆ U \ V := by
  sorry

end Set
end Aim
