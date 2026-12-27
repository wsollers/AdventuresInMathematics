import Aim.SetTheory.Theorems.Membership
import Aim.Common.Tactics
/-!
# Set inclusion

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

variable {X : Type u} [SetModel X]

/-- Every set is a subset of itself. -/
theorem subset_refl (S : Set X) :
    S ⊆ S := by
    change ∀ x : X, x ∈ S → x ∈ S
    intro x hx
    exact hx

/-- Inclusion is transitive. -/
theorem subset_trans {S T U : Set X} (hST : S ⊆ T) (hTU : T ⊆ U) :
    S ⊆ U := by
    change ∀ x : X, x ∈ S → x ∈ U
    intro x hx
    have hxt := hST hx
    have hxu := hTU hxt
    exact hxu

-- Bridge to core Lean: `calc` joins the steps of a chain of inclusions with
-- an instance of core Lean's `Trans` class. This one is `subset_trans`.
--
--   calc S ⊆ T := hST
--     _ ⊆ U := hTU

/-- A step `S ⊆ T` followed by a step `T ⊆ U` gives `S ⊆ U`. For `calc`. -/
instance :
    Trans (α := Set X) (· ⊆ ·) (· ⊆ ·) (· ⊆ ·) :=
    ⟨subset_trans⟩

/-- An element of a set belongs to every set that includes it. The element
comes first. -/
theorem mem_of_mem_of_subset {S T : Set X} {x : X}
    (hx : x ∈ S) (hST : S ⊆ T) : x ∈ T := by
    rw [Set.subset_def] at hST
    have hans := hST x hx
    exact hans

/-- An element of a set belongs to every set that includes it. The inclusion
comes first. -/
theorem mem_of_subset_of_mem {S T : Set X} {x : X}
    (hST : S ⊆ T) (hx : x ∈ S) : x ∈ T := by
    rw [Set.subset_def] at hST
    have hans := hST x hx
    exact hans

/-- Mutual inclusion gives equality. -/
theorem subset_antisymm {S T : Set X} (hST : S ⊆ T) (hTS : T ⊆ S) :
    S = T := by
    apply Set.ext
    intro x
    constructor
    . -- an element of S is in T, by S ⊆ T
        intro hxS
        exact hST hxS
    . -- an element of T is in S, by T ⊆ S
        intro hxT
        exact hTS hxT

/-- Equality is equivalent to mutual inclusion. -/
theorem eq_iff_subset_and_subset {S T : Set X} :
    S = T ↔ S ⊆ T ∧ T ⊆ S := by
    constructor
    . -- (⇒) equal sets are subsets of each other
        intro hset
        constructor
        . -- S ⊆ T
            rw [subset_def]
            intro x hxS
            rw [← hset]
            exact hxS
        . -- T ⊆ S
            rw [subset_def]
            intro x hxT
            rw [← hset.symm]
            exact hxT
    . -- (⇐) antisymmetry of inclusion
        intro hboth
        obtain ⟨hST, hTS⟩ := hboth
        have heq := subset_antisymm hST hTS
        exact heq

/-- Inclusion fails exactly when some element of S does not belong to T. -/
theorem not_subset_iff_exists_mem_notMem {S T : Set X} :
    ¬ (S ⊆ T) ↔ ∃ x : X, x ∈ S ∧ x ∉ T := by
    constructor
    . --
        intro hST
        rw [Set.subset_def] at hST
        push_neg at hST
        exact hST
    . --
        intro hx
        rw [Set.subset_def]
        push_neg
        exact hx

/-- Two sets are unequal exactly when some element belongs to just one of them. -/
theorem ne_iff_exists_distinguishing_element {S T : Set X} :
    S ≠ T ↔ ∃ x : X, (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := by
    constructor
    . --
        intro hNE
        rw [Ne] at hNE
        rw [eq_iff_subset_and_subset] at hNE
        push_neg +distrib at hNE
        rw [Set.subset_def] at hNE
        rw [Set.subset_def] at hNE
        push_neg at hNE
        obtain ⟨x, hx⟩ | ⟨x, hx⟩ := hNE
        . exact ⟨x, Or.inl hx⟩
        . exact ⟨x, Or.inr hx⟩
    . --
        intro hNE
        rw [Ne]
        rw [eq_iff_subset_and_subset]
        --push_neg +distrib
        rw [Set.subset_def]
        rw [Set.subset_def]
        intro hDis
        obtain ⟨x, hx⟩ := hNE
        obtain ⟨hxS, hxnT⟩ | ⟨hxT, hxnS⟩ := hx
        . --
            have hans := hDis.1 x hxS
            contradiction
        . --
            have hans := hDis.2 x hxT
            contradiction

/-- The empty set is a subset of every set. -/
theorem empty_subset (S : Set X) :
    (∅ : Set X) ⊆ S := by
    rw [subset_def]
    intro x hxin0
    exact False.elim (notMem_empty hxin0)

/-- Every set is a subset of the universal set. -/
theorem subset_univ (S : Set X) :
    S ⊆ univ := by
    rw [subset_def]
    intro x hinS
    apply mem_univ

/-- The first set lies in the union. -/
theorem subset_union_left (S T : Set X) :
    S ⊆ S ∪ T := by
    rw [subset_def]
    intro x hxinS
    rw [mem_union_iff]
    left
    exact hxinS


/-- The second set lies in the union. -/
theorem subset_union_right (S T : Set X) :
    T ⊆ S ∪ T := by
    rw [subset_def]
    intro x hxinT
    rw [mem_union_iff]
    right
    exact hxinT

/-- A union lies in a set exactly when both members do. -/
theorem union_subset_iff {S T U : Set X} :
    S ∪ T ⊆ U ↔ S ⊆ U ∧ T ⊆ U := by
    rw [subset_def]
    constructor
    . -- (⇒) if the union is inside U, so is each part
        intro hsub
        constructor
        . -- S ⊆ U
            rw [subset_def]
            intro x hxS
            have himp := hsub x
            apply himp
            rw [mem_union_iff]
            left
            exact hxS
        . -- T ⊆ U
            rw [subset_def]
            intro x hxT
            have himp := hsub x
            apply himp
            rw [mem_union_iff]
            right
            exact hxT
    . -- (⇐) if each part is inside U, so is the union
        rw [subset_def]
        rw [subset_def]
        intro hboth
        intro x
        intro hxST
        obtain ⟨hSU, hTU⟩ := hboth
        have hSUx := hSU x
        have hTUx := hTU x
        rw [mem_union_iff] at hxST
        rcases hxST with hxS | hxT
        · -- case x ∈ S
            have hxU := hSUx hxS
            exact hxU
        · -- case x ∈ T
            -- T ⊆ U takes x into U
            have hxU := hTUx hxT
            exact hxU

/-- An intersection lies in its first set. -/
theorem inter_subset_left (S T : Set X) :
    S ∩ T ⊆ S := by
    rw [subset_def]
    intro x hx
    rw [mem_inter_iff] at hx
    obtain ⟨hxS, hxT⟩ := hx
    exact hxS

/-- An intersection lies in its second set. -/
theorem inter_subset_right (S T : Set X) :
    S ∩ T ⊆ T := by
    rw [subset_def]
    intro x hx
    rw [mem_inter_iff] at hx
    obtain ⟨hxS, hxT⟩ := hx
    exact hxT

/-- A set lies in an intersection exactly when it lies in both sets. -/
theorem subset_inter_iff {S T U : Set X} :
    S ⊆ T ∩ U ↔ S ⊆ T ∧ S ⊆ U := by
    constructor
    ·
        intro h
        constructor
        · exact subset_trans h (inter_subset_left T U)
        · exact subset_trans h (inter_subset_right T U)
    ·
        intro h
        obtain ⟨hST, hSU⟩ := h
        rw [subset_def]
        intro x hxS
        rw [mem_inter_iff]
        exact ⟨hST hxS, hSU hxS⟩

/-- Union preserves inclusion in both arguments. -/
theorem union_mono {S T U V : Set X} (hSU : S ⊆ U) (hTV : T ⊆ V) :
    S ∪ T ⊆ U ∪ V := by
    rw [subset_def]
    intro x hxST
    rw [mem_union_iff] at hxST
    rw [subset_def] at hSU
    rw [subset_def] at hTV
    have hSUx := hSU x
    have hTVx := hTV x
    rcases hxST with hxS | hxT
    . -- case x ∈ S: then x ∈ U
        have hxU := hSUx hxS
        rw [mem_union_iff]
        left
        exact hxU
    . -- case x ∈ T: then x ∈ V
        have hxV := hTVx hxT
        rw [mem_union_iff]
        right
        exact hxV

/-- Intersection preserves inclusion in both arguments. -/
theorem inter_mono {S T U V : Set X} (hSU : S ⊆ U) (hTV : T ⊆ V) :
    S ∩ T ⊆ U ∩ V := by
    rw [subset_def]
    intro x hx
    rw [mem_inter_iff] at hx
    obtain ⟨hxS, hxT⟩ := hx
    rw [mem_inter_iff]
    exact ⟨hSU hxS, hTV hxT⟩

end Set
end Aim
