import Aim.Relations.Graph.Theorems.Graph.Image

/-! # The restriction of a graph to a set of inputs -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]
variable [SetModel X] {A : Set X}

theorem mem_restrict_iff {G : Graph X Y} {x : X} {y : Y} :
    (x, y) ∈ G.restrict A ↔ (x, y) ∈ G ∧ x ∈ A := by
    rw [Graph.restrict, Set.mem_setOf_iff]

theorem domain_restrict (G : Graph X Y) (A : Set X) :
    (G.restrict A).domain = G.domain ∩ A := by
    apply Set.ext
    intro x
    rw [mem_domain_iff, Set.mem_inter_iff]
    constructor
    . --
        intro hx
        obtain ⟨y, hy⟩ := hx
        rw [mem_restrict_iff] at hy
        exact ⟨mem_domain_iff.mpr ⟨y, hy.1⟩, hy.2⟩
    . --
        intro hx
        rw [mem_domain_iff] at hx
        obtain ⟨y, hxy⟩ := hx.1
        exact ⟨y, mem_restrict_iff.mpr ⟨hxy, hx.2⟩⟩

theorem range_restrict [SetModel Y] (G : Graph X Y) (A : Set X) :
    (G.restrict A).range = G.image A := by
    apply Set.ext
    intro y
    rw [mem_range_iff, mem_image_iff]
    constructor
    . --
        intro hy
        obtain ⟨x, hxy⟩ := hy
        rw [mem_restrict_iff] at hxy
        exact ⟨x, hxy.2, hxy.1⟩
    . --
        intro hy
        obtain ⟨x, hxA, hxy⟩ := hy
        exact ⟨x, mem_restrict_iff.mpr ⟨hxy, hxA⟩⟩

end Graph
end Aim
