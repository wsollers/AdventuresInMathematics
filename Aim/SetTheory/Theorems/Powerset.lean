import Aim.SetTheory.Theorems.Indexed
import Aim.SetTheory.Interface.Powerset

/-!
# Power sets

Statements are exercises for the learner, ordered by dependency.

Sources: Enderton, *Elements of Set Theory*, chapter 2, exercises 6, 7 and 10
(p. 26) and exercise 19 (p. 32); Halmos, *Naive Set Theory*, section 5
(pp. 19–20), including its exercise on power sets of intersections and
unions.

Cantor's theorem, that no function from a set onto its power set exists, is
about functions and belongs with `Aim/Functions`.
-/

namespace Aim
namespace Set

universe u v

/-- A set belongs to the power set of `T` exactly when it is a subset of `T`. -/
theorem mem_powerset_iff {X : Type u} {S T : Set X} :
    S ∈ 𝒫 T ↔ S ⊆ T := by
  rw [subset_def]
  constructor
  . --
    intro lhs
    intro x
    intro hS
    rw [powerset] at lhs
    have hxT : x ∈ T := lhs hS
    exact hxT
  . --
    intro lhs x hxS
    exact lhs x hxS

/-- The empty set belongs to every power set. -/
theorem empty_mem_powerset {X : Type u} (S : Set X) :
    ∅ ∈ 𝒫 S := by
  apply empty_subset

/-- Every set belongs to its own power set. -/
theorem mem_powerset_self {X : Type u} (S : Set X) :
    S ∈ 𝒫 S := by
  apply subset_refl

/-- Power set preserves and reflects inclusion. -/
theorem powerset_subset_powerset_iff {X : Type u} {S T : Set X} :
    𝒫 S ⊆ 𝒫 T ↔ S ⊆ T := by
  rw [subset_def]
  rw [subset_def]
  constructor
  . -- Forward direction (→): 𝒫 S ⊆ 𝒫 T → S ⊆ T
    intro lhs
    -- Step 1: Instantiate `lhs` at the subset `S` itself
    have hImp : S ∈ 𝒫 S → S ∈ 𝒫 T := lhs S
    -- Step 2: Prove `S ∈ 𝒫 S` (since `S ⊆ S`)
    have hS_in_PS : S ∈ 𝒫 S := by
      rw [mem_powerset_iff, subset_def]
      intro y hy
      exact hy
    -- Step 3: Apply `hImp` to get `S ∈ 𝒫 T`, then rewrite to `S ⊆ T`
    have hS_in_PT : S ∈ 𝒫 T := hImp hS_in_PS
    rw [mem_powerset_iff, subset_def] at hS_in_PT
    exact hS_in_PT
  . --
    intro lhs sX
    rw [mem_powerset_iff, subset_def]
    rw [mem_powerset_iff, subset_def]
    intro llhs
    intro x
    have gg := lhs x
    have jj := llhs x
    intro hx
    have hxS := jj hx
    exact gg hxS

/-- The power set of an intersection is the intersection of the power sets. -/
theorem powerset_inter {X : Type u} (S T : Set X) :
    𝒫 (S ∩ T) = 𝒫 S ∩ 𝒫 T := by
  apply Set.ext
  intro x
  rw [mem_powerset_iff]
  rw [mem_inter_iff]
  rw [mem_powerset_iff]
  constructor
  . --
    intro lhs
    constructor
    . --
      rw [subset_def] at lhs
      rw [subset_def]
      intro xx hxx
      have hxinter := lhs xx hxx
      rw [mem_inter_iff] at hxinter
      exact hxinter.1
    . --
      rw [mem_powerset_iff]
      intro xx hxx
      rw [subset_def] at lhs
      have hinter := lhs xx hxx
      rw [mem_inter_iff] at hinter
      exact hinter.2
  . --
    rw [subset_def]
    rw [mem_powerset_iff]
    rw [subset_def]
    rw [subset_def]
    intro xx hxx gxx
    rw [mem_inter_iff]
    have hh := xx.1 hxx gxx
    have gg := xx.2 hxx gxx
    have hans := And.intro hh gg
    exact hans

/-- The union of two power sets lies in the power set of the union. -/
theorem union_powerset_subset {X : Type u} (S T : Set X) :
    𝒫 S ∪ 𝒫 T ⊆ 𝒫 (S ∪ T) := by

  sorry

/-- The power set of a difference is never the difference of the power sets:
the empty set belongs to the first and not to the second. -/
theorem powerset_sdiff_ne {X : Type u} (S T : Set X) :
    𝒫 (S \ T) ≠ 𝒫 S \ 𝒫 T := by
  sorry

/-- The only subset of the empty set is the empty set. -/
theorem powerset_empty {X : Type u} :
    𝒫 (∅ : Set X) = {∅} := by
  apply Set.ext
  intro x
  constructor
  . -- Forward direction (→)
    intro hxP0
    rw [mem_powerset_iff] at hxP0
    rw [subset_def] at hxP0
    rw [mem_singleton_iff]
    apply Set.ext
    intro xx
    constructor
    . -- xx ∈ x → xx ∈ ∅
      have qq := hxP0 xx
      exact qq
    . -- xx ∈ ∅ → xx ∈ x
      intro jj
      contradiction
  . -- Reverse direction (←)
    rw [mem_powerset_iff]
    rw [subset_def]
    intro hx0 xx hxx
    rw [mem_singleton_iff] at hx0
    rw [hx0] at hxx
    exact hxx

/-- Every set is a subset of the universal set. -/
theorem powerset_univ {X : Type u} :
    𝒫 (Set.univ : Set X) = univ := by
  apply Set.ext
  rw [powerset]
  intro hX
  constructor
  . --
    intro hXT
    apply mem_univ
  . --
    intro hXU
    rw [mem_setOf_iff]
    rw [subset_def]
    intro x xhX
    apply mem_univ

/-- A singleton has two subsets (classical). -/
theorem powerset_singleton {X : Type u} (a : X) :
    𝒫 ({a} : Set X) = {∅, {a}} := by
  sorry

/-- The union of a power set is the set. -/
theorem sUnion_powerset {X : Type u} (S : Set X) :
    ⋃₀ 𝒫 S = S := by
  sorry

/-- The intersection of a power set is empty. -/
theorem sInter_powerset {X : Type u} (S : Set X) :
    ⋂₀ 𝒫 S = ∅ := by
  sorry

/-- Every collection lies in the power set of its union. -/
theorem subset_powerset_sUnion {X : Type u} (C : Collection X) :
    C ⊆ 𝒫 ⋃₀ C := by
  sorry

/-- A collection consists of subsets of `S` exactly when its union lies in `S`. -/
theorem subset_powerset_iff_sUnion_subset {X : Type u} {C : Collection X} {S : Set X} :
    C ⊆ 𝒫 S ↔ ⋃₀ C ⊆ S := by
  sorry

/-- The power set of a member of `C` belongs to the power set of the power
set of the union of `C`. -/
theorem powerset_mem_powerset_powerset_sUnion {X : Type u} {C : Collection X} {S : Set X}
    (hS : S ∈ C) : 𝒫 S ∈ 𝒫 𝒫 ⋃₀ C := by
  sorry

/-- The power set of an indexed intersection is the intersection of the power sets. -/
theorem powerset_iInter {X : Type u} {I : Type v} (F : Family I X) :
    𝒫 (⋂ i, F i) = (⋂ i, 𝒫 (F i)) := by
  sorry

/-- The union of the power sets lies in the power set of the indexed union. -/
theorem iUnion_powerset_subset {X : Type u} {I : Type v} (F : Family I X) :
    (⋃ i, 𝒫 (F i)) ⊆ 𝒫 (⋃ i, F i) := by
  sorry

end Set
end Aim
