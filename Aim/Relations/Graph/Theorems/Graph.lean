import Aim.SetTheory.Theorems.Product
import Aim.Relations.Product.Theorems.Product
import Aim.Relations.Graph.Interface.Graph

namespace Aim
namespace Graph

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- A pair belongs to the graph of `P` exactly when it satisfies `P`. -/
theorem mem_ofPredicate_iff {P : X × Y → Prop} {p : X × Y} :
    p ∈ ofPredicate P ↔ P p := by
    exact Set.mem_setOf_iff


/-- Reading the graph of a predicate on pairs recovers that predicate. -/
theorem toPredicate_ofPredicate (P : X × Y → Prop) :
    (ofPredicate P).toPredicate = P := by
    funext xy
    rw [toPredicate, mem_ofPredicate_iff]

/-- The graph of the membership predicate of `G` is `G` itself. -/
theorem ofPredicate_toPredicate (G : Graph X Y) :
    ofPredicate G.toPredicate = G := by
    rw [ofPredicate]
    apply Set.ext
    intro xy
    rw [Set.mem_setOf_iff]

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
        rw[Graph.domain]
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

        sorry
    . --
        intro hP
        sorry

-- Projections of unions, intersections and differences

/-- The domain of a union is the union of the domains. -/
theorem domain_union [SetModel X] (G H : Graph X Y) :
    π₁ (G ∪ H) = π₁ G ∪ π₁ H := by
    sorry

/-- The range of a union is the union of the ranges. -/
theorem range_union [SetModel Y] (G H : Graph X Y) :
    π₂ (G ∪ H) = π₂ G ∪ π₂ H := by
    sorry

/-- The domain of an intersection lies in the intersection of the domains. -/
theorem domain_inter_subset [SetModel X] (G H : Graph X Y) :
    π₁ (G ∩ H) ⊆ π₁ G ∩ π₁ H := by
    sorry

/-- The range of an intersection lies in the intersection of the ranges. -/
theorem range_inter_subset [SetModel Y] (G H : Graph X Y) :
    π₂ (G ∩ H) ⊆ π₂ G ∩ π₂ H := by
    sorry

/-- The difference of the domains lies in the domain of the difference. -/
theorem subset_domain_sdiff [SetModel X] (G H : Graph X Y) :
    π₁ G \ π₁ H ⊆ π₁ (G \ H) := by
    sorry

/-- The difference of the ranges lies in the range of the difference. -/
theorem subset_range_sdiff [SetModel Y] (G H : Graph X Y) :
    π₂ G \ π₂ H ⊆ π₂ (G \ H) := by
    sorry

-- The symmetry of the product and the inverse of a graph

section Inverse

variable [SetModel (Y × X)]

/-- The pair `(y, x)` belongs to the inverse exactly when `(x, y)` belongs to `G`. -/
theorem mem_inverse_iff {G : Graph X Y} {x : X} {y : Y} :
    (y, x) ∈ G.inverse ↔ (x, y) ∈ G := by
    sorry

/-- Product symmetry carries the pairs of `G` onto the pairs of its inverse. -/
theorem productSymmetry_mem_inverse_iff {G : Graph X Y} {p : X × Y} :
    productSymmetry p ∈ G.inverse ↔ p ∈ G := by
    sorry

/-- Taking the inverse twice recovers the graph. -/
theorem inverse_inverse (G : Graph X Y) :
    G.inverse.inverse = G := by
    sorry

/-- The domain of the inverse is the range of the original graph. -/
theorem domain_inverse [SetModel Y] (G : Graph X Y) :
    π₁ G.inverse = π₂ G := by
    sorry

/-- The range of the inverse is the domain of the original graph. -/
theorem range_inverse [SetModel X] (G : Graph X Y) :
    π₂ G.inverse = π₁ G := by
    sorry

/-- The inverse of `A ×ˢ B` is `B ×ˢ A`. This holds for all `A` and `B`.
Bourbaki, *Theory of Sets*, II, §3, no. 2, p. 78. -/
theorem inverse_prod [SetModel X] [SetModel Y] (A : Set X) (B : Set Y) :
    Graph.inverse (A ×ˢ B) = B ×ˢ A := by
    sorry

/-- Taking inverses preserves and reflects inclusion. -/
theorem inverse_subset_inverse_iff {G H : Graph X Y} :
    G.inverse ⊆ H.inverse ↔ G ⊆ H := by
    sorry

/-- Taking inverses is an order isomorphism between graphs on `X × Y` and
graphs on `Y × X`. Taking inverses in the other direction undoes it. -/
theorem inverse_order_isomorphism :
    Function.LeftInverse (inverse (X := Y) (Y := X)) (inverse (X := X) (Y := Y)) ∧
    Function.RightInverse (inverse (X := Y) (Y := X)) (inverse (X := X) (Y := Y)) ∧
    (∀ G H : Graph X Y, G.inverse ⊆ H.inverse ↔ G ⊆ H) := by
    sorry

/-- The inverse of a union is the union of the inverses. -/
theorem inverse_union (G H : Graph X Y) :
    (G ∪ H).inverse = G.inverse ∪ H.inverse := by
    sorry

/-- The inverse of an intersection is the intersection of the inverses. -/
theorem inverse_inter (G H : Graph X Y) :
    (G ∩ H).inverse = G.inverse ∩ H.inverse := by
    sorry

/-- The inverse of a difference is the difference of the inverses. -/
theorem inverse_sdiff (G H : Graph X Y) :
    (G \ H).inverse = G.inverse \ H.inverse := by
    sorry

end Inverse

-- Images, preimages, sections and fibers

/-- An output belongs to the image of `A` exactly when some input in `A`
is paired with it. -/
theorem mem_image_iff [SetModel X] [SetModel Y] {G : Graph X Y} {A : Set X} {y : Y} :
    y ∈ G.image A ↔ ∃ x : X, x ∈ A ∧ (x, y) ∈ G := by
    sorry

/-- An input belongs to the preimage of `B` exactly when it is paired
with some output in `B`. -/
theorem mem_preimage_iff [SetModel X] [SetModel Y] {G : Graph X Y} {B : Set Y} {x : X} :
    x ∈ G.preimage B ↔ ∃ y : Y, y ∈ B ∧ (x, y) ∈ G := by
    sorry

/-- The section at `x` contains `y` exactly when `G` contains `(x, y)`. -/
theorem mem_sectionAt_iff [SetModel Y] {G : Graph X Y} {x : X} {y : Y} :
    y ∈ G.sectionAt x ↔ (x, y) ∈ G := by
    sorry

/-- The fiber over `y` contains `x` exactly when `G` contains `(x, y)`. -/
theorem mem_fiber_iff [SetModel X] {G : Graph X Y} {x : X} {y : Y} :
    x ∈ G.fiber y ↔ (x, y) ∈ G := by
    sorry

/-- The section at `x` is the image of the singleton `{x}`. -/
theorem sectionAt_eq_image_singleton [SetModel X] [SetModel Y] (G : Graph X Y) (x : X) :
    G.sectionAt x = G.image {x} := by
    sorry

/-- The fiber over `y` is the preimage of the singleton `{y}`. -/
theorem fiber_eq_preimage_singleton [SetModel X] [SetModel Y] (G : Graph X Y) (y : Y) :
    G.fiber y = G.preimage {y} := by
    sorry

/-- The preimage of `B` is its image under the inverse. This holds for
every graph. -/
theorem preimage_eq_image_inverse [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) (B : Set Y) :
    G.preimage B = G.inverse.image B := by
    sorry

/-- As maps on sets, preimage under `G` and image under `G.inverse`
are equal. The inverse need not be single-valued. -/
theorem preimage_fun_eq_image_inverse [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) :
    G.preimage = G.inverse.image := by
    sorry

/-- Taking a preimage under the inverse gives the original image. -/
theorem preimage_inverse_eq_image [SetModel X] [SetModel Y] [SetModel (Y × X)]
    (G : Graph X Y) (A : Set X) :
    G.inverse.preimage A = G.image A := by
    sorry

/-- The fiber over `y` is the section of the inverse at `y`. -/
theorem fiber_eq_sectionAt_inverse [SetModel X] [SetModel (Y × X)]
    (G : Graph X Y) (y : Y) :
    G.fiber y = G.inverse.sectionAt y := by
    sorry

/-- The range is the image of the entire input space. -/
theorem range_eq_image_univ [SetModel X] [SetModel Y] (G : Graph X Y) :
    G.range = G.image Set.univ := by
    sorry

/-- The domain is the preimage of the entire output space. -/
theorem domain_eq_preimage_univ [SetModel X] [SetModel Y] (G : Graph X Y) :
    G.domain = G.preimage Set.univ := by
    sorry

/-- Restricting the first coordinate to `A` and projecting onto the
second coordinate gives the image of `A`. -/
theorem image_eq_range_inter_prod [SetModel X] [SetModel Y]
    (G : Graph X Y) (A : Set X) :
    G.image A = π₂ (G ∩ (A ×ˢ Set.univ)) := by
    sorry

/-- Restricting the second coordinate to `B` and projecting onto the
first coordinate gives the preimage of `B`. -/
theorem preimage_eq_domain_inter_prod [SetModel X] [SetModel Y]
    (G : Graph X Y) (B : Set Y) :
    G.preimage B = π₁ (G ∩ (Set.univ ×ˢ B)) := by
    sorry

/-- Going forward along `G` and back again recovers every element of `S`,
provided each element of `S` has an output. Other inputs with the same
outputs can appear too. In Bourbaki's notation, `S ⊆ G⁻¹(G(S))`.
*Theory of Sets*, II, §3, no. 3, p. 80. -/
theorem subset_preimage_image [SetModel X] [SetModel Y] {G : Graph X Y} {S : Set X}
    (hS : S ⊆ G.domain) : S ⊆ G.preimage (G.image S) := by
    sorry

-- Composition

/-- A pair belongs to the composite exactly when one intermediate element
witnesses both memberships. -/
theorem mem_comp_iff {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    {H : Graph Y Z} {G : Graph X Y} {x : X} {z : Z} :
    (x, z) ∈ H.comp G ↔ ∃ y : Y, (x, y) ∈ G ∧ (y, z) ∈ H := by
    sorry

/-- The image under the composite is obtained by taking the image
under `G` first and then under `H`. Bourbaki, *Theory of Sets*, II, §3,
no. 3, Proposition 5, p. 79. -/
theorem image_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) (A : Set X) :
    (H.comp G).image A = H.image (G.image A) := by
    sorry

/-- Preimages go back through `H` first and then through `G`. -/
theorem preimage_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) (C : Set Z) :
    (H.comp G).preimage C = G.preimage (H.preimage C) := by
    sorry

/-- An input of the composite is an input of `G` with some output in the
domain of `H`. Bourbaki, *Theory of Sets*, II, §3, no. 3, p. 79. -/
theorem domain_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel X] [SetModel Y] (H : Graph Y Z) (G : Graph X Y) :
    (H.comp G).domain = G.preimage H.domain := by
    sorry

/-- The outputs of the composite are the outputs of `H` at elements of the
range of `G`. Bourbaki, *Theory of Sets*, II, §3, no. 3, p. 79. -/
theorem range_comp {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]
    [SetModel Y] [SetModel Z] (H : Graph Y Z) (G : Graph X Y) :
    (H.comp G).range = H.image G.range := by
    sorry

section Restrictions

variable [SetModel X] {A : Set X}

theorem mem_restrict_iff {G : Graph X Y} {x : X} {y : Y} :
    (x, y) ∈ G.restrict A ↔ (x, y) ∈ G ∧ x ∈ A := by
    sorry

theorem domain_restrict (G : Graph X Y) (A : Set X) :
    (G.restrict A).domain = G.domain ∩ A := by
    sorry

theorem range_restrict [SetModel Y] (G : Graph X Y) (A : Set X) :
    (G.restrict A).range = G.image A := by
    sorry

end Restrictions

section Kernels

variable [SetModel (Y × X)] [SetModel (X × X)]

theorem mem_kernel_iff {G : Graph X Y} {a b : X} :
    (a, b) ∈ G.kernel ↔ ∃ y, (a, y) ∈ G ∧ (b, y) ∈ G := by
    sorry

theorem domain_kernel [SetModel X] (G : Graph X Y) :
    G.kernel.domain = G.domain := by
    sorry

end Kernels

end Graph
end Aim
