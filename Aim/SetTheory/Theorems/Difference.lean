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
  . -- (⇒) x ∈ S and x ∉ S cannot both hold
    intro hx
    rw [mem_sdiff_iff] at hx
    rw [and_not_self_iff] at hx
    contradiction
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    rw [mem_sdiff_iff]
    rw [and_not_self_iff]
    contradiction


/-- Removing empty leaves a set unchanged. -/
theorem sdiff_empty {X : Type u} (S : Set X) :
    S \ ∅ = S := by
  apply Set.ext
  intro x
  constructor
  . -- (⇒) take the membership in S
    intro hx
    rw [mem_sdiff_iff] at hx
    exact hx.1
  . -- (⇐) add that x ∉ ∅
    intro hxS
    rw [mem_sdiff_iff]
    constructor
    . -- x ∈ S
      exact hxS
    . -- x ∉ ∅
      apply notMem_empty

/-- Removing a set from empty leaves empty. -/
theorem empty_sdiff {X : Type u} (S : Set X) :
    ∅ \ S = ∅ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  constructor
  . -- (⇒) take the membership in ∅
    intro hx
    exact hx.1
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    constructor
    . -- x ∈ ∅
      trivial
    . -- x ∉ S: nothing is in ∅
      contradiction

/-- Removing universal leaves empty. -/
theorem sdiff_univ {X : Type u} (S : Set X) :
    S \ univ = ∅ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  constructor
  . -- (⇒) x ∉ univ is impossible
    intro hx
    have hxS := hx.1
    have hxnUniv := hx.2
    exact hxnUniv mem_univ
  . -- (⇐) nothing is in ∅
    intro hxEmpty
    constructor
    . -- x ∈ S
      contradiction
    . -- x ∉ univ
      intro hxUniv
      contradiction

/-- Removing a set from universal gives its complement. -/
theorem univ_sdiff {X : Type u} (S : Set X) :
    univ \ S = Sᶜ := by
  apply Set.ext
  intro x
  rw [mem_sdiff_iff]
  rw [mem_compl_iff]
  constructor
  . -- (⇒) take x ∉ S
    intro hx
    exact hx.2
  . -- (⇐) every element is in univ
    intro hxnS
    exact And.intro mem_univ hxnS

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
  intro hx
  have hxU := hSU hx.1
  rw [subset_def] at hVT
  have himp := hVT x
  have hContra : ¬x ∈ T → ¬ x ∈ V := mt (hVT x)
  have hxnV := hContra hx.2
  exact And.intro hxU hxnV

end Set
end Aim
