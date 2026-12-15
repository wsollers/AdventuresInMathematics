/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Theorems.Indexed
import Aim.OrderTheory.Orders.PartialOrder
import Aim.OrderTheory.Bounds.Bounds

/-!
# Sets Ordered by Inclusion

The sets of elements of `X` form a partial order under inclusion: `S ≤ T`
means `S ⊆ T`. With that instance the vocabulary of
`Aim/OrderTheory/Bounds/Bounds.lean` applies to a collection `C : Collection X`, and
the phrases of ordinary mathematics become statements:

| Phrase | Statement |
|---|---|
| `S` is the smallest set in `C` | `IsLeast C S` |
| `S` is the largest set in `C` | `IsGreatest C S` |
| `T` contains every set in `C` | `IsUpperBound C T` |
| `T` is contained in every set in `C` | `IsLowerBound C T` |
| `T` is the smallest set containing every set in `C` | `IsLUB C T` |
| `T` is the largest set contained in every set in `C` | `IsGLB C T` |

Uniqueness needs no new theorem. Inclusion is antisymmetric, so
`IsLeast.unique`, `IsGreatest.unique`, `IsLUB.unique` and `IsGLB.unique`
apply to collections as they stand.

A collection is a set of sets, so a statement about collections is the same
statement one level up: the smallest topology containing a subbasis is
`IsLeast` for a set of collections, with no new definition.

The instance is given, with its four laws cited from
`Aim/SetTheory/Theorems/Subset.lean`. Every theorem is an exercise for the
learner, ordered by dependency. The
monotonicity of the set operations is in `Aim/SetTheory/Theorems/`:
`union_mono`, `inter_mono`, `sdiff_mono`, `compl_subset_compl`,
`iUnion_mono`, `iInter_mono`, `sUnion_mono`, `sInter_anti` and
`powerset_subset_powerset_iff`.
-/

namespace Aim

universe u v

namespace Set

-- ## 1. The partial order

/-- Sets are partially ordered by inclusion: `S ≤ T` is `S ⊆ T`, and `S < T`
says that `S` is a proper subset of `T`. -/
instance {X : Type u} : PartialOrder (Set X) where
  le := fun S T => S ⊆ T
  lt := fun S T => S ⊆ T ∧ ¬T ⊆ S
  le_refl := by
    intro S
    exact Set.subset_refl S
  le_trans := by
    intro S T U hST hTU
    exact Set.subset_trans hST hTU
  lt_iff_le_not_le := by
    intro S T
    exact Iff.rfl
  le_antisymm := by
    intro S T hST hTS
    exact Set.subset_antisymm hST hTS

/-- The order on sets is inclusion.

  ∀ S T : Set X,  S ≤ T ↔ S ⊆ T -/
theorem le_iff_subset {X : Type u} {S T : Set X} :
    S ≤ T ↔ S ⊆ T := by
  constructor
  . -- (⇒) the order on sets is inclusion
    intro hle
    rw [Set.subset_def]
    intro x hxS
    have hxT := hle hxS
    exact hxT
  . -- (⇐) inclusion is the order on sets
    intro hsub
    exact hsub

/-- The strict order on sets is proper inclusion.

  ∀ S T : Set X,  S < T ↔ S ⊆ T ∧ ¬T ⊆ S -/
theorem lt_iff_subset_and_not_subset {X : Type u} {S T : Set X} :
    S < T ↔ S ⊆ T ∧ ¬T ⊆ S := by
  exact Iff.rfl

-- ## 2. Bounds of a collection, stated with inclusion

/-- A set is an upper bound of a collection exactly when it contains every
member.

  ∀ C : Collection X, ∀ T : Set X,  IsUpperBound C T ↔ ∀ S, S ∈ C → S ⊆ T -/
theorem isUpperBound_iff_forall_subset {X : Type u} {C : Collection X} {T : Set X} :
    IsUpperBound C T ↔ ∀ S, S ∈ C → S ⊆ T := by
  constructor
  . --
    intro hub S
    rw [IsUpperBound] at hub
    intro hinclus
    exact le_iff_subset.mp (hub S hinclus)
  . --
    intro hmem
    rw [IsUpperBound]
    intro S
    intro hsc
    exact le_iff_subset.mpr (hmem S hsc)

/-- A set is a lower bound of a collection exactly when it is contained in
every member.

  ∀ C : Collection X, ∀ T : Set X,  IsLowerBound C T ↔ ∀ S, S ∈ C → T ⊆ S -/
theorem isLowerBound_iff_forall_subset {X : Type u} {C : Collection X} {T : Set X} :
    IsLowerBound C T ↔ ∀ S, S ∈ C → T ⊆ S := by
  constructor
  . --
    intro hub S
    rw [IsLowerBound] at hub
    intro hinclus
    exact le_iff_subset.mp (hub S hinclus)
  . --
    intro hmem
    rw [IsLowerBound]
    intro S
    intro hsc
    exact le_iff_subset.mpr (hmem S hsc)

/-- The smallest set in a collection: a member contained in every member.

  ∀ C : Collection X, ∀ S : Set X,  IsLeast C S ↔ S ∈ C ∧ ∀ T, T ∈ C → S ⊆ T -/
theorem isLeast_iff_forall_subset {X : Type u} {C : Collection X} {S : Set X} :
    IsLeast C S ↔ S ∈ C ∧ ∀ T, T ∈ C → S ⊆ T := by
  exact Iff.rfl -- isLeast -> isLowerBound

/-- The largest set in a collection: a member containing every member.

  ∀ C : Collection X, ∀ S : Set X,  IsGreatest C S ↔ S ∈ C ∧ ∀ T, T ∈ C → T ⊆ S -/
theorem isGreatest_iff_forall_subset {X : Type u} {C : Collection X} {S : Set X} :
    IsGreatest C S ↔ S ∈ C ∧ ∀ T, T ∈ C → T ⊆ S := by
  exact Iff.rfl -- like above greatest -> upperbound

-- ## 3. Every collection is bounded

/-- The universal set contains every member of every collection. -/
theorem isUpperBound_univ {X : Type u} (C : Collection X) :
    IsUpperBound C univ := by
  rw [IsUpperBound]
  intro S hSC
  rw [le_iff_subset]
  exact Set.subset_univ S


/-- The empty set is contained in every member of every collection. -/
theorem isLowerBound_empty {X : Type u} (C : Collection X) :
    IsLowerBound C ∅ := by
  rw [IsLowerBound]
  intro X hXinC
  rw [le_iff_subset]
  exact Set.empty_subset X

/-- Every collection is bounded above. -/
corollary bddAbove_collection {X : Type u} (C : Collection X) :
    BddAbove C := by
  have gg := isUpperBound_univ C
  have gg2 := bddAbove_of_mem_upperBounds gg
  exact gg2

/-- Every collection is bounded below. -/
corollary bddBelow_collection {X : Type u} (C : Collection X) :
    BddBelow C := by
  have gg := isLowerBound_empty C
  have gg2 := bddBelow_of_mem_lowerBounds gg
  exact gg2

/-- The empty set is the smallest of all sets. The collection of all sets of
elements of `X` is `univ` at the type `Set X`. -/
theorem isLeast_empty {X : Type u} :
    IsLeast (univ (X := Set X)) ∅ := by
  rw [IsLeast]
  constructor
  . --
    trivial
  . --
    exact isLowerBound_empty univ

/-- The universal set is the largest of all sets. -/
theorem isGreatest_univ {X : Type u} :
    IsGreatest (univ (X := Set X)) univ := by
  rw [IsGreatest]
  constructor
  . --
    trivial
  . --
    exact isUpperBound_univ univ

-- ## 4. Unions are least upper bounds, intersections greatest lower bounds
--
-- Each is two facts already stated in `Theorems/Indexed.lean`, put together.
-- For `⋃₀` they are `subset_sUnion` and `sUnion_subset_iff`.

/-- The union of a collection is the smallest set containing every member. -/
theorem isLUB_sUnion {X : Type u} (C : Collection X) :
    IsLUB C (⋃₀ C) := by
  sorry

/-- The intersection of a collection is the largest set contained in every
member. -/
theorem isGLB_sInter {X : Type u} (C : Collection X) :
    IsGLB C (⋂₀ C) := by
  sorry

/-- The union of a family is the smallest set containing every `F i`. -/
theorem isLUB_iUnion {X : Type u} {I : Type v} (F : Family I X) :
    IsLUB (Family.range F) (⋃ i, F i) := by
  sorry

/-- The intersection of a family is the largest set contained in every
`F i`. -/
theorem isGLB_iInter {X : Type u} {I : Type v} (F : Family I X) :
    IsGLB (Family.range F) (⋂ i, F i) := by
  sorry

/-- The union of two sets is the smallest set containing both. -/
theorem isLUB_union {X : Type u} (S T : Set X) :
    IsLUB ({S, T} : Collection X) (S ∪ T) := by
  sorry

/-- The intersection of two sets is the largest set contained in both. -/
theorem isGLB_inter {X : Type u} (S T : Set X) :
    IsGLB ({S, T} : Collection X) (S ∩ T) := by
  sorry

-- ## 5. The smallest and the largest member of a collection
--
-- `⋂₀ C` is always a lower bound of `C`. It is the smallest member of `C`
-- exactly when it is itself a member. Every construction of "the smallest
-- set such that" is this fact, with a proof that the intersection is a
-- member.

/-- If the intersection of a collection is a member, it is the smallest
member. -/
theorem isLeast_sInter_of_mem {X : Type u} {C : Collection X} (hC : ⋂₀ C ∈ C) :
    IsLeast C (⋂₀ C) := by
  sorry

/-- The smallest member of a collection is its intersection. -/
theorem eq_sInter_of_isLeast {X : Type u} {C : Collection X} {S : Set X}
    (hS : IsLeast C S) : S = ⋂₀ C := by
  sorry

/-- A collection has a smallest member exactly when its intersection is a
member. -/
theorem exists_isLeast_iff_sInter_mem {X : Type u} {C : Collection X} :
    (∃ S, IsLeast C S) ↔ ⋂₀ C ∈ C := by
  sorry

/-- If the union of a collection is a member, it is the largest member. -/
theorem isGreatest_sUnion_of_mem {X : Type u} {C : Collection X} (hC : ⋃₀ C ∈ C) :
    IsGreatest C (⋃₀ C) := by
  sorry

/-- The largest member of a collection is its union. -/
theorem eq_sUnion_of_isGreatest {X : Type u} {C : Collection X} {S : Set X}
    (hS : IsGreatest C S) : S = ⋃₀ C := by
  sorry

/-- A collection has a largest member exactly when its union is a member. -/
theorem exists_isGreatest_iff_sUnion_mem {X : Type u} {C : Collection X} :
    (∃ S, IsGreatest C S) ↔ ⋃₀ C ∈ C := by
  sorry

-- ## 6. Uniqueness
--
-- No new argument is needed: the theorems of `Bounds.lean` apply, because
-- inclusion is antisymmetric. Each example is one citation of
-- `IsLeast.unique` or `IsGreatest.unique`.

/-- A collection has at most one smallest member. -/
example {X : Type u} {C : Collection X} {S T : Set X}
    (hS : IsLeast C S) (hT : IsLeast C T) : S = T := by
    --rw [IsLeast] at hS
    --rw [IsLeast] at hT
    apply Set.ext
    intro x
    constructor
    . --
      intro hxS
      rw [IsLeast] at hS
      rw [IsLeast] at hT
      --have gg := hs hxS
      --have gg := isLowerBound_iff_forall_subset hS
      rw [lowerBounds] at hT
      rw [lowerBounds] at hS
      sorry
    . --

      sorry

/-- A collection has at most one largest member. -/
example {X : Type u} {C : Collection X} {S T : Set X}
    (hS : IsGreatest C S) (hT : IsGreatest C T) : S = T := by
  sorry

end Set

end Aim
