import Aim.SetTheory.Theorems.Product
import Aim.Relations.Graph.Interface.Graph

/-! # The domain and the range of a graph -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

-- Projections and the smallest product containing a graph

/-- An element belongs to the domain of `G` exactly when it occurs as
the first coordinate of a pair in `G`. -/
theorem mem_domain_iff [SetModel X] {G : Graph X Y} {x : X} :
    x ∈ π₁ G ↔ ∃ y : Y, (x, y) ∈ G := by
    rw [Graph.domain, Set.mem_setOf_iff]

/-- An element belongs to the range of `G` exactly when it occurs as
the second coordinate of a pair in `G`. -/
theorem mem_range_iff [SetModel Y] {G : Graph X Y} {y : Y} :
    y ∈ π₂ G ↔ ∃ x : X, (x, y) ∈ G := by
    rw [Graph.range, Set.mem_setOf_iff]

/-- Every graph lies in the product of its domain and range. -/
theorem subset_domain_prod_range [SetModel X] [SetModel Y] (G : Graph X Y) :
    G ⊆ π₁ G ×ˢ π₂ G := by
    rw [Set.subset_def]
    intro xy hxy
    obtain ⟨x, y⟩ := xy
    rw [Set.mem_prod_iff]
    constructor
    . --
        rw [Graph.domain]
        rw [Set.mem_setOf_iff]
        refine ⟨y, hxy⟩
    . --
        rw[Graph.range]
        rw [Set.mem_setOf_iff]
        refine ⟨x, hxy⟩

/-- A product contains `G` exactly when its first factor contains the
domain of `G` and its second factor contains the range of `G`. -/
theorem subset_prod_iff [SetModel X] [SetModel Y] {G : Graph X Y}
    {A : Set X} {B : Set Y} :
    G ⊆ A ×ˢ B ↔ π₁ G ⊆ A ∧ π₂ G ⊆ B := by
    constructor
    . --
        intro hG
        rw [Set.subset_def] at hG
        rw [Set.subset_def]
        constructor
        . --
            intro x hx
            have gg := Graph.mem_domain_iff.mp hx
            obtain ⟨y, hxy⟩ := gg
            have hp := hG (x, y) hxy
            exact (Set.mem_prod_iff.mp hp).1
        . --
            rw [Set.subset_def]
            intro y hy
            rw [Graph.mem_range_iff] at hy
            obtain ⟨x, hxy⟩ := hy
            have hp := hG (x,y) hxy
            exact (Set.mem_prod_iff.mp hp).2
    . --
        intro hP
        rw [Set.subset_def]
        intro p hp
        obtain ⟨x, y⟩ := p
        rw [Set.mem_prod_iff]
        constructor
        ·
            have hx : x ∈ π₁ G := Graph.mem_domain_iff.mpr ⟨y, hp⟩
            exact Set.subset_def.mp hP.1 x hx
        ·
            have hy : y ∈ π₂ G := Graph.mem_range_iff.mpr ⟨x, hp⟩
            exact Set.subset_def.mp hP.2 y hy

-- Projections of unions, intersections and differences

/-- The domain of a union is the union of the domains. -/
theorem domain_union [SetModel X] (G H : Graph X Y) :
    π₁ (G ∪ H) = π₁ G ∪ π₁ H := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hp1
        rw [Graph.mem_domain_iff] at hp1
        rw [Set.mem_union_iff]
        rw [Graph.mem_domain_iff, Graph.mem_domain_iff]
        obtain ⟨y, hxy⟩ := hp1
        rw [Set.mem_union_iff] at hxy
        rcases hxy with hG | hH
        . --
            left
            exact ⟨y, hG⟩
        . --
            right
            exact ⟨y, hH⟩
    . --
        intro hu
        rw [Graph.mem_domain_iff]
        rw [Set.mem_union_iff, Graph.mem_domain_iff, Graph.mem_domain_iff] at hu
        rcases hu with ⟨y, hyG⟩ | ⟨y, hyH⟩
        · --
            refine ⟨y, ?_⟩
            exact Set.mem_union_iff.mpr (Or.inl hyG)
        . --
            refine ⟨y, ?_⟩
            exact Set.mem_union_iff.mpr (Or.inr hyH)

/-- The range of a union is the union of the ranges. -/
theorem range_union [SetModel Y] (G H : Graph X Y) :
    π₂ (G ∪ H) = π₂ G ∪ π₂ H := by
    apply Set.ext
    intro y0
    constructor
    . -- [==>
        intro yGUH
        rw [Graph.mem_range_iff] at yGUH
        rw [Set.mem_union_iff]
        rw [Graph.mem_range_iff]
        rw [Graph.mem_range_iff]
        obtain ⟨x, hx⟩ := yGUH
        rw [Set.mem_union_iff] at hx
        rcases hx with hxG | hxH
        . --
            left
            exact ⟨x, hxG⟩
        . --
            right
            exact ⟨x, hxH⟩
    . -- <==]
        intro yOr
        rw [Set.mem_union_iff] at yOr
        rw [Graph.mem_range_iff, Graph.mem_range_iff] at yOr
        rw [Graph.mem_range_iff]
        rcases yOr with ⟨x, hxG⟩ | ⟨x, hxH⟩
        · --
            refine ⟨x, ?_⟩
            exact Set.mem_union_iff.mpr (Or.inl hxG)
        . --
            refine ⟨x, ?_⟩
            exact Set.mem_union_iff.mpr (Or.inr hxH)

/-- The domain of an intersection lies in the intersection of the domains. -/
theorem domain_inter_subset [SetModel X] (G H : Graph X Y) :
    π₁ (G ∩ H) ⊆ π₁ G ∩ π₁ H := by
    rw [Set.subset_def]
    intro x hx
    rw [Graph.mem_domain_iff] at hx
    obtain ⟨y, hy⟩ := hx
    rw [Set.mem_inter_iff] at hy
    obtain ⟨hyG, hyH⟩ := hy
    rw [Set.mem_inter_iff]
    constructor
    . --
        rw [Graph.mem_domain_iff]
        exact ⟨y, hyG⟩
    . --
        rw [Graph.mem_domain_iff]
        exact ⟨y, hyH⟩

/-- The range of an intersection lies in the intersection of the ranges. -/
theorem range_inter_subset [SetModel Y] (G H : Graph X Y) :
    π₂ (G ∩ H) ⊆ π₂ G ∩ π₂ H := by
    rw [Set.subset_def]
    intro y hinter
    rw [Set.mem_inter_iff]
    rw [Graph.mem_range_iff] at hinter
    obtain ⟨x, hx⟩ := hinter
    constructor
    . --
        rw [Graph.mem_range_iff]
        rw [Set.mem_inter_iff] at hx
        exact ⟨x, hx.1⟩
    . --
        rw [Graph.mem_range_iff]
        rw [Set.mem_inter_iff] at hx
        exact ⟨x, hx.2⟩

/-- The difference of the domains lies in the domain of the difference. -/
theorem subset_domain_sdiff [SetModel X] (G H : Graph X Y) :
    π₁ G \ π₁ H ⊆ π₁ (G \ H) := by
    rw [Set.subset_def]
    intro x hx
    obtain ⟨hxG, hxH⟩ := Set.mem_sdiff_iff.mp hx
    obtain ⟨y, hxy⟩ := Graph.mem_domain_iff.mp hxG
    refine Graph.mem_domain_iff.mpr ⟨y, Set.mem_sdiff_iff.mpr ⟨hxy, ?_⟩⟩
    intro hxyH
    exact hxH (Graph.mem_domain_iff.mpr ⟨y, hxyH⟩)

/-- The difference of the ranges lies in the range of the difference. -/
theorem subset_range_sdiff [SetModel Y] (G H : Graph X Y) :
    π₂ G \ π₂ H ⊆ π₂ (G \ H) := by
    rw [Set.subset_def]
    intro y hy
    obtain ⟨hyG, hyH⟩ := Set.mem_sdiff_iff.mp hy
    obtain ⟨x, hxy⟩ := Graph.mem_range_iff.mp hyG
    refine Graph.mem_range_iff.mpr ⟨x, Set.mem_sdiff_iff.mpr ⟨hxy, ?_⟩⟩
    intro hxyH
    exact hyH (Graph.mem_range_iff.mpr ⟨x, hxyH⟩)

end Graph
end Aim
