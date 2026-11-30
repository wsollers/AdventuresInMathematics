import Aim.SetTheory.Theorems.Complement

/-!
# Set difference

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

/-- Difference is intersection with a complement. -/
theorem sdiff_eq_inter_compl {X : Type u} (S T : Set X) :
    S \ T = S ∩ Tᶜ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  rw [mem_inter_iff]
  rw [mem_compl_iff]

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
    univ \ S = Sᶜ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  rw [mem_compl_iff]
  constructor
  . --
    intro lhs
    exact lhs.2
  . --
    intro lhs
    exact And.intro mem_univ lhs

/-- Difference lies in its first set. -/
theorem sdiff_subset {X : Type u} (S T : Set X) :
    S \ T ⊆ S := by
  rw [subset_def]
  intro x
  rw [mem_sdiff_iff]
  intro lhs
  exact lhs.1

/-- Difference preserves inclusion in its first argument and reverses it in the second. -/
theorem sdiff_mono {X : Type u} {S T U V : Set X} (hSU : S ⊆ U) (hVT : V ⊆ T) :
    S \ T ⊆ U \ V := by
  rw [subset_def]
  intro x
  rw [mem_sdiff_iff]
  rw [mem_sdiff_iff]
  intro lhs
  have hxU := hSU lhs.1
  rw [subset_def] at hVT
  have gg := hVT x
  have hContra : ¬x ∈ T → ¬ x ∈ V := mt (hVT x)
  have hxnv := hContra lhs.2
  exact And.intro hxU hxnv

end Set
end Aim
