import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Powerset

/-!
# Power sets

Statements are exercises for the learner, ordered by dependency.

Sources: Enderton, *Elements of Set Theory*, chapter 2, exercises 6, 7 and 10
(p. 26) and exercise 19 (p. 32); Halmos, *Naive Set Theory*, section 5
(pp. 19–20), including its exercise on power sets of intersections and
unions.

Cantor's theorem, that no function from a set onto its power set exists, is
about functions and belongs with `Aim/Relations/Functions`.
-/

namespace Aim
namespace Set

universe u v

variable {X : Type u} [SetModel X] [SetModel (Set X)]

/-- A set belongs to the power set of `T` exactly when it is a subset of `T`. -/
theorem mem_powerset_iff {S T : Set X} :
    S ∈ 𝒫 T ↔ S ⊆ T := by
    exact mem_setOf_iff

/-- The empty set belongs to every power set. -/
theorem empty_mem_powerset (S : Set X) :
    ∅ ∈ 𝒫 S := by
    rw [mem_powerset_iff]
    apply empty_subset

/-- Every set belongs to its own power set. -/
theorem mem_powerset_self (S : Set X) :
    S ∈ 𝒫 S := by
    rw [mem_powerset_iff]
    apply subset_refl

/-- Power set preserves and reflects inclusion. -/
theorem powerset_subset_powerset_iff {S T : Set X} :
    𝒫 S ⊆ 𝒫 T ↔ S ⊆ T := by
    rw [subset_def]
    rw [subset_def]
    constructor
    . -- (⇒) apply the hypothesis to S itself
        intro hsub
        -- Step 1: Instantiate `lhs` at the subset `S` itself
        have hImp : S ∈ 𝒫 S → S ∈ 𝒫 T := hsub S
        -- Step 2: Prove `S ∈ 𝒫 S` (since `S ⊆ S`)
        have hS_in_PS : S ∈ 𝒫 S := by
            rw [mem_powerset_iff, subset_def]
            intro y hy
            exact hy
        -- Step 3: Apply `hImp` to get `S ∈ 𝒫 T`, then rewrite to `S ⊆ T`
        have hS_in_PT : S ∈ 𝒫 T := hImp hS_in_PS
        rw [mem_powerset_iff, subset_def] at hS_in_PT
        exact hS_in_PT
    . -- (⇐) a subset of S is a subset of T
        intro hST A
        rw [mem_powerset_iff, subset_def]
        rw [mem_powerset_iff, subset_def]
        intro hAS
        intro x
        have hSTx := hST x
        have hASx := hAS x
        intro hxA
        have hxS := hASx hxA
        exact hSTx hxS

/-- The power set of an intersection is the intersection of the power sets. -/
theorem powerset_inter (S T : Set X) :
    𝒫 (S ∩ T) = 𝒫 S ∩ 𝒫 T := by
    apply Set.ext
    intro A
    rw [mem_powerset_iff]
    rw [mem_inter_iff]
    rw [mem_powerset_iff]
    constructor
    . -- (⇒) a subset of S ∩ T is a subset of each
        intro hAST
        constructor
        . -- A ⊆ S
            rw [subset_def] at hAST
            rw [subset_def]
            intro x hxA
            have hxST := hAST x hxA
            rw [mem_inter_iff] at hxST
            exact hxST.1
        . -- A ⊆ T
            rw [mem_powerset_iff]
            intro x hxA
            rw [subset_def] at hAST
            have hxST := hAST x hxA
            rw [mem_inter_iff] at hxST
            exact hxST.2
    . -- (⇐) a subset of both is a subset of S ∩ T
        rw [subset_def]
        rw [mem_powerset_iff]
        rw [subset_def]
        rw [subset_def]
        intro hboth x hxA
        rw [mem_inter_iff]
        have hxS := hboth.1 x hxA
        have hxT := hboth.2 x hxA
        have hgoal := And.intro hxS hxT
        exact hgoal

/-- The union of two power sets lies in the power set of the union. -/
theorem union_powerset_subset (S T : Set X) :
    𝒫 S ∪ 𝒫 T ⊆ 𝒫 (S ∪ T) := by
    rw [union_subset_iff]
    rw [powerset_subset_powerset_iff, powerset_subset_powerset_iff]
    exact ⟨subset_union_left S T, subset_union_right S T⟩

/-- The difference of two power sets excludes the empty set as a member
and contains the empty collection as a subset. -/
theorem empty_notMem_powerset_sdiff_and_subset (S T : Set X) :
    ∅ ∉ 𝒫 S \ 𝒫 T ∧ ∅ ⊆ 𝒫 S \ 𝒫 T := by
    exact Collection.empty_notMem_sdiff_and_subset (𝒫 S) (𝒫 T) (empty_mem_powerset T)

/-- No power set equals the difference of two power sets. -/
theorem powerset_ne_sdiff_powerset (S T U : Set X) :
    𝒫 U ≠ 𝒫 S \ 𝒫 T := by
    intro hx
    have h := empty_mem_powerset U
    rw [hx] at h
    exact (empty_notMem_powerset_sdiff_and_subset S T).1 h

/-- The power set of a difference is never the difference of the power sets. -/
theorem powerset_sdiff_ne (S T : Set X) :
    𝒫 (S \ T) ≠ 𝒫 S \ 𝒫 T := by
    exact powerset_ne_sdiff_powerset S T (S \ T)

/-- The only subset of the empty set is the empty set. -/
theorem powerset_empty :
    𝒫 (∅ : Set X) = {∅} := by
    apply Set.ext
    intro A
    constructor
    . -- (⇒) a subset of ∅ is ∅
        intro hA
        rw [mem_powerset_iff] at hA
        rw [subset_def] at hA
        rw [mem_singleton_iff]
        apply Set.ext
        intro x
        constructor
        . -- an element of A is in ∅
            have himp := hA x
            exact himp
        . -- nothing is in ∅
            intro hxEmpty
            exact False.elim (notMem_empty hxEmpty)
    . -- (⇐) ∅ is a subset of ∅
        rw [mem_powerset_iff]
        rw [subset_def]
        intro hA x hxA
        rw [mem_singleton_iff] at hA
        rw [hA] at hxA
        exact hxA

/-- Every set is a subset of the universal set. -/
theorem powerset_univ :
    𝒫 (Set.univ : Set X) = univ := by
    apply Set.ext
    rw [powerset]
    intro A
    constructor
    . -- (⇒) every set is in univ
        intro hA
        apply mem_univ
    . -- (⇐) every set is a subset of univ
        intro hA
        rw [mem_setOf_iff]
        rw [subset_def]
        intro x hxA
        apply mem_univ

/-- A singleton has two subsets (classical). -/
theorem powerset_singleton (a : X) :
    𝒫 ({a} : Set X) = {∅, {a}} := by
    apply Set.ext
    intro S
    rw [mem_powerset_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    ·
        intro hs
        by_cases ha : a ∈ S
        ·
            right
            apply subset_antisymm hs
            intro x hx
            rw [mem_singleton_iff] at hx
            rw [hx]
            exact ha
        ·
            left
            apply subset_antisymm _ (empty_subset S)
            intro x hx
            have hxa := hs hx
            rw [mem_singleton_iff] at hxa
            rw [hxa] at hx
            exact False.elim (ha hx)
    ·
        intro hS
        cases hS with
        | inl h =>
            rw [h]
            exact empty_subset {a}
        | inr h =>
            rw [h]
            exact subset_refl {a}

/-- The union of a power set is the set. -/
theorem sUnion_powerset (S : Set X) :
    ⋃₀ 𝒫 S = S := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hx
        rw [powerset] at hx
        rw [mem_sUnion_iff] at hx
        obtain ⟨hS, hSIn, hXhs⟩ := hx
        rw [mem_setOf_iff] at hSIn
        exact hSIn hXhs
    . --
        intro hx
        rw [mem_sUnion_iff]
        rw [powerset]
        refine ⟨S, ?_, ?_⟩
        rw [mem_setOf_iff]
        exact Set.subset_refl S
        exact hx

/-- The intersection of a power set is empty. -/
theorem sInter_powerset (S : Set X) :
    ⋂₀ 𝒫 S = ∅ := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hx
        rw [powerset] at hx
        rw [mem_sInter_iff] at hx
        have hh := hx ∅
        rw [mem_setOf_iff] at hh
        exact hx ∅ (empty_mem_powerset S)
    . --
        intro hx
        have hFalse : False := notMem_empty hx
        exact False.elim hFalse

/-- Every collection lies in the power set of its union. -/
theorem subset_powerset_sUnion (C : Collection X) :
    C ⊆ 𝒫 ⋃₀ C := by
    rw [powerset]
    intro S hS
    rw [mem_setOf_iff]
    rw [subset_def]
    intro x hx
    rw [mem_sUnion_iff]
    exact ⟨S, hS, hx⟩

/-- A collection consists of subsets of `S` exactly when its union lies in `S`. -/
theorem subset_powerset_iff_sUnion_subset {C : Collection X} {S : Set X} :
    C ⊆ 𝒫 S ↔ ⋃₀ C ⊆ S := by
    constructor
    ·
        intro hc
        have h := sUnion_mono hc
        rw [sUnion_powerset] at h
        exact h
    ·
        intro uC
        have hC : C ⊆ 𝒫 (⋃₀ C) := subset_powerset_sUnion C
        have hP : 𝒫 (⋃₀ C) ⊆ 𝒫 S := powerset_subset_powerset_iff.mpr uC
        exact Collection.subset_trans hC hP

/-- The power set of a member of `C` belongs to the power set of the power
set of the union of `C`. -/
theorem powerset_mem_powerset_powerset_sUnion [SetModel (Set (Set X))] {C : Collection X} {S : Set X}
    (hS : S ∈ C) : 𝒫 S ∈ 𝒫 𝒫 ⋃₀ C := by
    rw [mem_powerset_iff]
    rw [powerset_subset_powerset_iff]
    exact subset_sUnion hS

/-- The power set of an indexed intersection is the intersection of the power sets. -/
theorem powerset_iInter {I : Type v} (F : Family I X) :
    𝒫 (⋂ i, F i) = (⋂ i, 𝒫 (F i)) := by
    apply Set.ext
    intro S
    rw [mem_powerset_iff]
    rw [mem_iInter_iff]
    rw [subset_iInter_iff]
    rw [forall_congr]
    intro i
    rw [← mem_powerset_iff]

/-- The union of the power sets lies in the power set of the indexed union. -/
theorem iUnion_powerset_subset {I : Type v} (F : Family I X) :
    (⋃ i, 𝒫 (F i)) ⊆ 𝒫 (⋃ i, F i) := by
    rw [iUnion_subset_iff]
    intro i
    rw [powerset_subset_powerset_iff]
    exact subset_iUnion F i

end Set
end Aim
