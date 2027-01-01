import Aim.Relations.Graph.Theorems.Graph.Comp

/-! # The kernel of a graph -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]
variable [SetModel (Y × X)] [SetModel (X × X)]

theorem mem_kernel_iff {G : Graph X Y} {a b : X} :
    (a, b) ∈ G.kernel ↔ ∃ y, (a, y) ∈ G ∧ (b, y) ∈ G := by
    rw [Graph.kernel, mem_comp_iff]
    constructor
    . --
        intro h
        obtain ⟨y, hay, hyb⟩ := h
        exact ⟨y, hay, mem_inverse_iff.mp hyb⟩
    . --
        intro h
        obtain ⟨y, hay, hby⟩ := h
        exact ⟨y, hay, mem_inverse_iff.mpr hby⟩

theorem domain_kernel [SetModel X] (G : Graph X Y) :
    G.kernel.domain = G.domain := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hx
        rw [mem_domain_iff] at hx
        obtain ⟨b, hxb⟩ := hx
        rw [mem_kernel_iff] at hxb
        obtain ⟨y, hxy, -⟩ := hxb
        rw [mem_domain_iff]
        exact ⟨y, hxy⟩
    . --
        intro hx
        rw [mem_domain_iff] at hx
        obtain ⟨y, hxy⟩ := hx
        rw [mem_domain_iff]
        refine ⟨x, ?_⟩
        rw [mem_kernel_iff]
        exact ⟨y, hxy, hxy⟩

end Graph
end Aim
