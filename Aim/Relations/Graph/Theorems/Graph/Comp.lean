import Aim.Relations.Graph.Theorems.Graph.Image

/-!
# The composite of two graphs

Membership in a composite, and its images, preimages, domain and range.
The diagonal and the laws of composition are in
`Theorems/Composition.lean`.
-/

namespace Aim
namespace Graph

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- A pair belongs to the composite exactly when one intermediate element
witnesses both memberships. -/
theorem mem_comp_iff {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    {H : Graph Y Z} {G : Graph X Y} {x : X} {z : Z} :
    (x, z) ∈ H.comp G ↔ ∃ y : Y, (x, y) ∈ G ∧ (y, z) ∈ H := by
    rw [Graph.comp, Set.mem_setOf_iff]

/-- The image under the composite is obtained by taking the image
under `G` first and then under `H`. Bourbaki, *Theory of Sets*, II, §3,
no. 3, Proposition 5, p. 79. -/
theorem image_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) (A : Set X) :
    (H.comp G).image A = H.image (G.image A) := by
    apply Set.ext
    intro z
    rw [mem_image_iff]
    constructor
    . --
        intro hz
        obtain ⟨x, hxA, hxz⟩ := hz
        rw [mem_comp_iff] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        rw [mem_image_iff]
        refine ⟨y, ?_, hyz⟩
        rw [mem_image_iff]
        exact ⟨x, hxA, hxy⟩
    . --
        intro hz
        rw [mem_image_iff] at hz
        obtain ⟨y, hyGA, hyz⟩ := hz
        rw [mem_image_iff] at hyGA
        obtain ⟨x, hxA, hxy⟩ := hyGA
        refine ⟨x, hxA, ?_⟩
        rw [mem_comp_iff]
        exact ⟨y, hxy, hyz⟩

/-- Preimages go back through `H` first and then through `G`. -/
theorem preimage_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) (C : Set Z) :
    (H.comp G).preimage C = G.preimage (H.preimage C) := by
    apply Set.ext
    intro x
    rw [mem_preimage_iff]
    constructor
    . --
        intro hx
        obtain ⟨z, hzC, hxz⟩ := hx
        rw [mem_comp_iff] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        rw [mem_preimage_iff]
        refine ⟨y, ?_, hxy⟩
        rw [mem_preimage_iff]
        exact ⟨z, hzC, hyz⟩
    . --
        intro hx
        rw [mem_preimage_iff] at hx
        obtain ⟨y, hyHC, hxy⟩ := hx
        rw [mem_preimage_iff] at hyHC
        obtain ⟨z, hzC, hyz⟩ := hyHC
        exact ⟨z, hzC, mem_comp_iff.mpr ⟨y, hxy, hyz⟩⟩

/-- An input of the composite is an input of `G` with some output in the
domain of `H`. Bourbaki, *Theory of Sets*, II, §3, no. 3, p. 79. -/
theorem domain_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] (H : Graph Y Z) (G : Graph X Y) :
    (H.comp G).domain = G.preimage H.domain := by
    apply Set.ext
    intro x
    rw [mem_domain_iff, mem_preimage_iff]
    constructor
    . --
        intro hx
        obtain ⟨z, hxz⟩ := hx
        rw [mem_comp_iff] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        exact ⟨y, mem_domain_iff.mpr ⟨z, hyz⟩, hxy⟩
    . --
        intro hx
        obtain ⟨y, hyH, hxy⟩ := hx
        rw [mem_domain_iff] at hyH
        obtain ⟨z, hyz⟩ := hyH
        exact ⟨z, mem_comp_iff.mpr ⟨y, hxy, hyz⟩⟩

/-- The outputs of the composite are the outputs of `H` at elements of the
range of `G`. Bourbaki, *Theory of Sets*, II, §3, no. 3, p. 79. -/
theorem range_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) :
    (H.comp G).range = H.image G.range := by
    apply Set.ext
    intro z
    rw [mem_range_iff, mem_image_iff]
    constructor
    . --
        intro hz
        obtain ⟨x, hxz⟩ := hz
        rw [mem_comp_iff] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        refine ⟨y, ?_, hyz⟩
        exact mem_range_iff.mpr ⟨x, hxy⟩
    . --
        intro hz
        obtain ⟨y, hyRG, hyz⟩ := hz
        rw [mem_range_iff] at hyRG
        obtain ⟨x, hxy⟩ := hyRG
        exact ⟨x, mem_comp_iff.mpr ⟨y, hxy, hyz⟩⟩

end Graph
end Aim
