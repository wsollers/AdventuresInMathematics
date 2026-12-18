import Aim.SetTheory.Theorems.Complement
import Aim.SetTheory.Family

/-!
# Arbitrary unions and intersections

Statements are exercises for the learner, ordered by dependency. A family is
written `F : Family I X` and a collection `C : Collection X`. The membership
lemmas for `⋃`, `⋂`, `⋃₀` and `⋂₀` are in `Theorems/Membership.lean`.
-/

namespace Aim
namespace Set

universe u v

/-- Every member lies in the indexed union. -/
theorem subset_iUnion {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  sorry

/-- An indexed union lies in a set exactly when every member does. -/
theorem iUnion_subset_iff {X : Type u} {I : Type v} {F : Family I X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  sorry

/-- The indexed intersection lies in each member. -/
theorem iInter_subset {X : Type u} {I : Type v} (F : Family I X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  sorry

/-- A set lies in an indexed intersection exactly when it lies in each member. -/
theorem subset_iInter_iff {X : Type u} {I : Type v} {F : Family I X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  sorry

/-- Indexed union preserves pointwise inclusion. -/
theorem iUnion_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  sorry

/-- Indexed intersection preserves pointwise inclusion. -/
theorem iInter_mono {X : Type u} {I : Type v} {F G : Family I X} (hFG : ∀ i, F i ⊆ G i) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  sorry

/-- A union over an empty index type is empty. -/
theorem iUnion_eq_empty_of_isEmpty {X : Type u} {I : Type v} (F : Family I X) (hI : ∀ i : I, False) :
    (⋃ i, F i) = ∅ := by
  sorry

/-- An intersection over an empty index type is universal. -/
theorem iInter_eq_univ_of_isEmpty {X : Type u} {I : Type v} (F : Family I X) (hI : ∀ i : I, False) :
    (⋂ i, F i) = univ := by
  sorry

/-- Intersection distributes over arbitrary union. -/
theorem inter_iUnion {X : Type u} {I : Type v} (S : Set X) (F : Family I X) :
    S ∩ (⋃ i, F i) = (⋃ i, S ∩ F i) := by
  sorry

/-- Union distributes over arbitrary intersection (classical). -/
theorem union_iInter {X : Type u} {I : Type v} (S : Set X) (F : Family I X) :
    S ∪ (⋂ i, F i) = (⋂ i, S ∪ F i) := by
  sorry

/-- Indexed De Morgan: complement of a union is the intersection of complements. -/
theorem compl_iUnion {X : Type u} {I : Type v} (F : Family I X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  sorry

/-- Indexed De Morgan: complement of an intersection is the union of complements (classical). -/
theorem compl_iInter {X : Type u} {I : Type v} (F : Family I X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  sorry

/-- Every member of a collection lies in its union. -/
theorem subset_sUnion {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  intro x hx
  have hand := And.intro hS hx
  rw [mem_sUnion_iff]
  exact ⟨S, hand⟩

/-- A collection union lies in a set exactly when every member does. -/
theorem sUnion_subset_iff {X : Type u} {C : Collection X} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  constructor
  . --
    intro hC hSX hxC
    have gg := subset_sUnion hxC
    rw [subset_def]
    intro x hX
    have ht := (hC (gg hX))
    exact ht
  . --
    intro hW
    intro x hC
    rw [mem_sUnion_iff] at hC
    obtain ⟨hX, hh⟩ := hC
    have gg := ((hW hX) hh.1) hh.2
    exact gg

/-- A collection intersection lies in each member. -/
theorem sInter_subset {X : Type u} {C : Collection X} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  rw [subset_def]
  intro x hC
  rw [mem_sInter_iff] at hC
  have hans := (hC S) hS
  exact hans

/-- A set lies in a collection intersection exactly when it lies in every member. -/
theorem subset_sInter_iff {X : Type u} {C : Collection X} {S : Set X} :
    S ⊆ ⋂₀ C ↔ ∀ T, T ∈ C → S ⊆ T := by
  constructor
  . --
    intro hSC hX hC
    rw [subset_def]
    intro x hS
    rw [subset_def] at hSC
    have gg := ((hSC x) hS)
    rw [mem_sInter_iff] at gg
    have qq := (gg hX) hC
    exact qq
  . --
    intro hTC
    rw [subset_def]
    intro x hS
    rw [mem_sInter_iff]
    intro hSS hC

    have gg := (hTC hSS) hC
    rw [subset_def] at gg
    have hans := gg x hS
    exact hans

/-- Adding sets enlarges their union. -/
theorem sUnion_mono {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  rw [subset_def]
  intro x hxUC
  rw [mem_sUnion_iff] at hxUC
  obtain ⟨hSX, hh⟩ := hxUC
  rw [mem_sUnion_iff]
  refine ⟨hSX, ?_⟩
  rw [subset_def] at hCD
  have gg := hCD hSX hh.1
  have hans := And.intro gg hh.2
  exact hans

/-- Adding sets shrinks their intersection. -/
theorem sInter_anti {X : Type u} {C D : Collection X} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  rw [subset_def] at hCD
  rw [subset_def]
  intro x hID
  rw [mem_sInter_iff]
  rw [mem_sInter_iff] at hID
  intro hS hSC
  have ff := (hCD hS) hSC
  have gg := (hID hS) ff
  exact gg

/-- The union of the empty collection is empty. -/
theorem sUnion_empty {X : Type u}  :
    ⋃₀ (∅ : Collection X) = ∅ := by
  sorry

/-- The intersection of the empty collection is universal. -/
theorem sInter_empty {X : Type u}  :
    ⋂₀ (∅ : Collection X) = univ := by
  sorry

/-- The intersection of the collection whose members are `S` and `T` is
`S ∩ T`. -/
theorem sInter_pair {X : Type u} (S T : Set X) :
    ⋂₀ ({S, T} : Collection X) = S ∩ T := by
  sorry

/-- Forgetting the indices preserves the union. -/
theorem sUnion_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  sorry

/-- Forgetting the indices preserves the intersection. -/
theorem sInter_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  sorry

-- ## Two collections (Enderton, chapter 2, exercises 21 and 22, p. 32)

/-- The union of two collections taken together is the union of their unions. -/
theorem sUnion_union {X : Type u} (C D : Collection X) :
    ⋃₀ (C ∪ D) = ⋃₀ C ∪ ⋃₀ D := by
  sorry

/-- The intersection of two collections taken together is the intersection of
their intersections. -/
theorem sInter_union {X : Type u} (C D : Collection X) :
    ⋂₀ (C ∪ D) = ⋂₀ C ∩ ⋂₀ D := by
  sorry

-- ## Two indices

/-- Two indexed unions can be taken in either order. -/
theorem iUnion_comm {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋃ j, F i j) = (⋃ j, ⋃ i, F i j) := by
  sorry

/-- Two indexed intersections can be taken in either order. -/
theorem iInter_comm {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋂ i, ⋂ j, F i j) = (⋂ j, ⋂ i, F i j) := by
  sorry

/-- A union of intersections lies in the intersection of the unions. The
reverse inclusion fails in general. -/
theorem iUnion_iInter_subset {X : Type u} {I J : Type v} (F : I → J → Set X) :
    (⋃ i, ⋂ j, F i j) ⊆ (⋂ j, ⋃ i, F i j) := by
  sorry

end Set
end Aim
