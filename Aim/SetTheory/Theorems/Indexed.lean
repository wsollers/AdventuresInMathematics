import Aim.SetTheory.Theorems.Complement
import Aim.SetTheory.Interface.Family

/-!
# Arbitrary unions and intersections

Statements are exercises for the learner, ordered by dependency.
-/

namespace Aim
namespace Set

universe u v

/-- Membership in a collection intersection means membership in every member. -/
theorem mem_sInter_iff {X : Type u} {C : Set (Set X)} {x : X} :
    x ∈ ⋂₀ C ↔ ∀ S, S ∈ C → x ∈ S := by

  sorry

/-- Every member lies in the indexed union. -/
theorem subset_iUnion {X : Type u} {I : Type v} (F : I → Set X) (i : I) :
    F i ⊆ (⋃ j, F j) := by
  sorry

/-- An indexed union lies in a set exactly when every member does. -/
theorem iUnion_subset_iff {X : Type u} {I : Type v} {F : I → Set X} {T : Set X} :
    (⋃ i, F i) ⊆ T ↔ ∀ i, F i ⊆ T := by
  sorry

/-- The indexed intersection lies in each member. -/
theorem iInter_subset {X : Type u} {I : Type v} (F : I → Set X) (i : I) :
    (⋂ j, F j) ⊆ F i := by
  sorry

/-- A set lies in an indexed intersection exactly when it lies in each member. -/
theorem subset_iInter_iff {X : Type u} {I : Type v} {F : I → Set X} {S : Set X} :
    S ⊆ (⋂ i, F i) ↔ ∀ i, S ⊆ F i := by
  sorry

/-- Indexed union preserves pointwise inclusion. -/
theorem iUnion_mono {X : Type u} {I : Type v} {F G : I → Set X} (hFG : ∀ i, F i ⊆ G i) :
    (⋃ i, F i) ⊆ (⋃ i, G i) := by
  sorry

/-- Indexed intersection preserves pointwise inclusion. -/
theorem iInter_mono {X : Type u} {I : Type v} {F G : I → Set X} (hFG : ∀ i, F i ⊆ G i) :
    (⋂ i, F i) ⊆ (⋂ i, G i) := by
  sorry

/-- A union over an empty index type is empty. -/
theorem iUnion_eq_empty_of_isEmpty {X : Type u} {I : Type v} (F : I → Set X) (hI : ∀ i : I, False) :
    (⋃ i, F i) = ∅ := by
  sorry

/-- An intersection over an empty index type is universal. -/
theorem iInter_eq_univ_of_isEmpty {X : Type u} {I : Type v} (F : I → Set X) (hI : ∀ i : I, False) :
    (⋂ i, F i) = univ := by
  sorry

/-- Intersection distributes over arbitrary union. -/
theorem inter_iUnion {X : Type u} {I : Type v} (S : Set X) (F : I → Set X) :
    S ∩ (⋃ i, F i) = (⋃ i, S ∩ F i) := by
  sorry

/-- Union distributes over arbitrary intersection (classical). -/
theorem union_iInter {X : Type u} {I : Type v} (S : Set X) (F : I → Set X) :
    S ∪ (⋂ i, F i) = (⋂ i, S ∪ F i) := by
  sorry

/-- Indexed De Morgan: complement of a union is the intersection of complements. -/
theorem compl_iUnion {X : Type u} {I : Type v} (F : I → Set X) :
    (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) := by
  sorry

/-- Indexed De Morgan: complement of an intersection is the union of complements (classical). -/
theorem compl_iInter {X : Type u} {I : Type v} (F : I → Set X) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) := by
  sorry

/-- Every member of a collection lies in its union. -/
theorem subset_⋃₀ {X : Type u} {C : Set (Set X)} {S : Set X} (hS : S ∈ C) :
    S ⊆ ⋃₀ C := by
  sorry

/-- A collection union lies in a set exactly when every member does. -/
theorem sUnion_subset_iff {X : Type u} {C : Set (Set X)} {T : Set X} :
    ⋃₀ C ⊆ T ↔ ∀ S, S ∈ C → S ⊆ T := by
  sorry

/-- A collection intersection lies in each member. -/
theorem sInter_subset {X : Type u} {C : Set (Set X)} {S : Set X} (hS : S ∈ C) :
    ⋂₀ C ⊆ S := by
  sorry

/-- A set lies in a collection intersection exactly when it lies in every member. -/
theorem subset_sInter_iff {X : Type u} {C : Set (Set X)} {S : Set X} :
    S ⊆ ⋂₀ C ↔ ∀ T, T ∈ C → S ⊆ T := by
  sorry

/-- Adding sets enlarges their union. -/
theorem sUnion_mono {X : Type u} {C D : Set (Set X)} (hCD : C ⊆ D) :
    ⋃₀ C ⊆ ⋃₀ D := by
  sorry

/-- Adding sets shrinks their intersection. -/
theorem sInter_anti {X : Type u} {C D : Set (Set X)} (hCD : C ⊆ D) :
    ⋂₀ D ⊆ ⋂₀ C := by
  sorry

/-- The union of the empty collection is empty. -/
theorem sUnion_empty {X : Type u}  :
    ⋃₀ (∅ : Set (Set X)) = ∅ := by
  sorry

/-- The intersection of the empty collection is universal. -/
theorem sInter_empty {X : Type u}  :
    ⋂₀ (∅ : Set (Set X)) = univ := by
  sorry

/-- Forgetting the indices preserves the union. -/
theorem sUnion_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋃₀ (Family.range F) = (⋃ i, F i) := by
  sorry

/-- Forgetting the indices preserves the intersection. -/
theorem sInter_range {X : Type u} {I : Type v} (F : Family I X) :
    ⋂₀ (Family.range F) = (⋂ i, F i) := by
  sorry

end Set
end Aim
