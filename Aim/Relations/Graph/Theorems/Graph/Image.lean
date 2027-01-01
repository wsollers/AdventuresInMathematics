import Aim.Relations.Graph.Theorems.Graph.Inverse

/-! # Images, preimages, sections and fibers of a graph -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- An output belongs to the image of `A` exactly when some input in `A`
is paired with it. -/
theorem mem_image_iff [SetModel X] [SetModel Y] {G : Graph X Y} {A : Set X} {y : Y} :
    y ∈ G.image A ↔ ∃ x : X, x ∈ A ∧ (x, y) ∈ G := by
    constructor
    . --
        intro img
        rw [image] at img
        rw [Set.mem_setOf_iff] at img
        exact img
    . --
        intro h
        rw [Graph.image, Set.mem_setOf_iff]
        exact h

/-- An input belongs to the preimage of `B` exactly when it is paired
with some output in `B`. -/
theorem mem_preimage_iff [SetModel X] [SetModel Y] {G : Graph X Y} {B : Set Y} {x : X} :
    x ∈ G.preimage B ↔ ∃ y : Y, y ∈ B ∧ (x, y) ∈ G := by
    constructor
    . --
        intro pimage
        rw [preimage, Set.mem_setOf_iff] at pimage
        exact pimage
    . --
        intro h
        rw [preimage, Set.mem_setOf_iff]
        exact h

/-- The section at `x` contains `y` exactly when `G` contains `(x, y)`. -/
theorem mem_sectionAt_iff [SetModel Y] {G : Graph X Y} {x : X} {y : Y} :
    y ∈ G.sectionAt x ↔ (x, y) ∈ G := by
    constructor
    . --
        intro s
        rw [sectionAt, Set.mem_setOf_iff] at s
        exact s
    . --
        intro s
        rw [sectionAt, Set.mem_setOf_iff]
        exact s

/-- The fiber over `y` contains `x` exactly when `G` contains `(x, y)`. -/
theorem mem_fiber_iff [SetModel X] {G : Graph X Y} {x : X} {y : Y} :
    x ∈ G.fiber y ↔ (x, y) ∈ G := by
    constructor
    . --
        intro f
        rw [fiber, Set.mem_setOf_iff] at f
        exact f
    . --
        intro f
        rw [fiber, Set.mem_setOf_iff]
        exact f

/-- The section at `x` is the image of the singleton `{x}`. -/
theorem sectionAt_eq_image_singleton [SetModel X] [SetModel Y] (G : Graph X Y) (x : X) :
    G.sectionAt x = G.image {x} := by
    apply Set.ext
    intro y
    constructor
    . --
        intro s
        rw [image, Set.mem_setOf_iff]
        rw [sectionAt, Set.mem_setOf_iff] at s
        refine ⟨x, ?_, s⟩
        rw [Set.mem_singleton_iff]
    . --
        intro s
        rw [image, Set.mem_setOf_iff] at s
        rw [sectionAt, Set.mem_setOf_iff]
        obtain ⟨x', hx', hxy⟩ := s
        rw [Set.mem_singleton_iff] at hx'
        subst x'
        exact hxy

/-- The fiber over `y` is the preimage of the singleton `{y}`. -/
theorem fiber_eq_preimage_singleton [SetModel X] [SetModel Y] (G : Graph X Y) (y : Y) :
    G.fiber y = G.preimage {y} := by
    apply Set.ext
    intro x
    rw [mem_fiber_iff, mem_preimage_iff]
    constructor
    . --
        intro hG
        have yey : y = y := by rfl
        let yy := Set.mem_singleton_iff.mpr yey
        refine ⟨y, yy, hG⟩
    . --
        intro hG
        obtain ⟨y', hy', hxy'⟩ := hG
        rw [Set.mem_singleton_iff] at hy'
        subst y'
        exact hxy'

/-- The preimage of `B` is its image under the inverse. This holds for
every graph. -/
theorem preimage_eq_image_inverse [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) (B : Set Y) :
    G.preimage B = G.inverse.image B := by
    apply Set.ext
    intro x
    constructor
    . --
        intro pre
        rw [mem_image_iff]
        rw [mem_preimage_iff] at pre
        obtain ⟨y', hy', hxy'⟩ := pre
        refine ⟨y', hy', ?_⟩
        exact mem_inverse_iff.mpr hxy'
    . --
        intro invimg
        rw [mem_image_iff] at invimg
        rw [mem_preimage_iff]
        obtain ⟨y', hy', hxy'⟩ := invimg
        refine ⟨y', hy', ?_⟩
        exact mem_inverse_iff.mp hxy'

/-- As maps on sets, preimage under `G` and image under `G.inverse`
are equal. The inverse need not be single-valued. -/
theorem preimage_fun_eq_image_inverse [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) :
    G.preimage = G.inverse.image := by
    funext B
    exact preimage_eq_image_inverse G B

/-- Taking a preimage under the inverse gives the original image. -/
theorem preimage_inverse_eq_image [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) (A : Set X) :
    G.inverse.preimage A = G.image A := by
    rw [preimage_eq_image_inverse G.inverse A, inverse_inverse]

/-- The fiber over `y` is the section of the inverse at `y`. -/
theorem fiber_eq_sectionAt_inverse [SetModel X] [SetModel (Y × X)]
    (G : Graph X Y) (y : Y) :
    G.fiber y = G.inverse.sectionAt y := by
    apply Set.ext
    intro x
    rw [mem_fiber_iff, mem_sectionAt_iff, mem_inverse_iff]

/-- The range is the image of the entire input space. -/
theorem range_eq_image_univ [SetModel X] [SetModel Y] (G : Graph X Y) :
    G.range = G.image Set.univ := by
    apply Set.ext
    intro x
    rw [mem_range_iff, mem_image_iff]
    constructor
    . --
        intro g
        obtain ⟨y, hyx⟩ := g
        exact ⟨y, Set.mem_univ, hyx⟩
    . --
        intro g
        obtain ⟨y, univ, hyx⟩ := g
        exact ⟨y, hyx⟩

/-- The domain is the preimage of the entire output space. -/
theorem domain_eq_preimage_univ [SetModel X] [SetModel Y] (G : Graph X Y) :
    G.domain = G.preimage Set.univ := by
    apply Set.ext
    intro x
    rw [mem_domain_iff, mem_preimage_iff]
    constructor
    . --
        intro g
        obtain ⟨y ,hxy⟩ := g
        exact ⟨y, Set.mem_univ, hxy⟩
    . --
        intro g
        obtain ⟨y, univ, hyx⟩ := g
        exact ⟨y, hyx⟩

/-- Restricting the first coordinate to `A` and projecting onto the
second coordinate gives the image of `A`. -/
theorem image_eq_range_inter_prod [SetModel X] [SetModel Y]
    (G : Graph X Y) (A : Set X) :
    G.image A = π₂ (G ∩ (A ×ˢ Set.univ)) := by
    apply Set.ext
    intro y
    constructor
    . --
        intro img
        rw [mem_image_iff] at img
        rw [mem_range_iff, ]
        obtain ⟨x, xA, xG⟩ := img
        refine ⟨x, ?_⟩
        rw [Set.mem_inter_iff, Set.mem_prod_iff]
        exact ⟨xG, xA, Set.mem_univ⟩
    . --
        intro pr
        rw [mem_image_iff]
        rw [mem_range_iff] at pr
        obtain ⟨x, hx⟩ := pr
        rw [Set.mem_inter_iff, Set.mem_prod_iff] at hx
        exact ⟨x, hx.2.1, hx.1⟩

/-- Restricting the second coordinate to `B` and projecting onto the
first coordinate gives the preimage of `B`. -/
theorem preimage_eq_domain_inter_prod [SetModel X] [SetModel Y]
    (G : Graph X Y) (B : Set Y) :
    G.preimage B = π₁ (G ∩ (Set.univ ×ˢ B)) := by
    apply Set.ext
    intro x
    constructor
    . --
        intro pre
        rw [mem_preimage_iff] at pre
        rw [mem_domain_iff]
        obtain ⟨y, xyB, xyG⟩ := pre
        refine ⟨y, ?_⟩
        rw [Set.mem_inter_iff, Set.mem_prod_iff]
        refine ⟨xyG, Set.mem_univ, xyB⟩
    . --
        intro dom
        rw [mem_domain_iff] at dom
        obtain ⟨y, hy⟩ := dom
        rw [Set.mem_inter_iff, Set.mem_prod_iff] at hy
        rw [mem_preimage_iff]
        exact ⟨y, hy.2.2, hy.1⟩

/-- Going forward along `G` and back again recovers every element of `S`,
provided each element of `S` has an output. Other inputs with the same
outputs can appear too. In Bourbaki's notation, `S ⊆ G⁻¹(G(S))`.
*Theory of Sets*, II, §3, no. 3, p. 80. -/
theorem subset_preimage_image [SetModel X] [SetModel Y] {G : Graph X Y} {S : Set X}
    (hS : S ⊆ G.domain) : S ⊆ G.preimage (G.image S) := by
    rw [Set.subset_def]
    intro x hxS
    rw [mem_preimage_iff]
    rw [Set.subset_def] at hS
    have hxD := hS x hxS
    rw [mem_domain_iff] at hxD
    obtain ⟨y, hxy⟩ := hxD
    refine ⟨y, ?_, hxy⟩
    rw [mem_image_iff]
    exact ⟨x, hxS, hxy⟩

end Graph
end Aim
