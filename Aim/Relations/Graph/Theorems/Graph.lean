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

-- The symmetry of the product and the inverse of a graph

section Inverse

variable [SetModel (Y × X)]

/-- The pair `(y, x)` belongs to the inverse exactly when `(x, y)` belongs to `G`. -/
theorem mem_inverse_iff {G : Graph X Y} {x : X} {y : Y} :
    (y, x) ∈ G.inverse ↔ (x, y) ∈ G := by
    constructor
    . --
        intro hin
        rw [Graph.inverse] at hin
        rw [productSymmetry] at hin
        rw [Set.mem_setOf_iff] at hin
        rw [Prod.swap] at hin
        exact hin
    . --
        intro hin
        rw [Graph.inverse]
        rw [productSymmetry]
        rw [Set.mem_setOf_iff]
        rw [Prod.swap]
        exact hin

/-- Product symmetry carries the pairs of `G` onto the pairs of its inverse. -/
theorem productSymmetry_mem_inverse_iff {G : Graph X Y} {p : X × Y} :
    productSymmetry p ∈ G.inverse ↔ p ∈ G := by
    --
    constructor
    . --
        intro hsymm
        rw [productSymmetry] at hsymm
        rw [mem_inverse_iff] at hsymm
        exact hsymm
    . --
        intro hp
        rw [mem_inverse_iff]
        exact hp

/-- Taking the inverse twice recovers the graph. -/
theorem inverse_inverse (G : Graph X Y) :
    G.inverse.inverse = G := by
    apply Set.ext
    intro x
    constructor
    . --
        intro hinvinv
        rw [mem_inverse_iff, mem_inverse_iff] at hinvinv
        exact hinvinv
    . --
        intro xg
        rw [mem_inverse_iff, mem_inverse_iff]
        exact xg

/-- The domain of the inverse is the range of the original graph. -/
theorem domain_inverse [SetModel Y] (G : Graph X Y) :
    π₁ G.inverse = π₂ G := by
    apply Set.ext
    intro y
    constructor
    . --
        intro hy
        rw [Graph.inverse] at hy
        rw [Graph.mem_range_iff]
        --rw [productSymmetry] at hy
        rw [Graph.mem_domain_iff] at hy
        obtain ⟨x, p⟩ := hy
        rw [Set.mem_setOf_iff] at p
        --rw [productSymmetry] at p
        --rw [Prod.swap] at p
        exact ⟨x, p⟩
    . --
        intro hy
        rw [Graph.inverse]
        rw [Graph.mem_domain_iff]
        rw [Graph.mem_range_iff] at hy
        obtain ⟨x, hx⟩ := hy
        rw [productSymmetry]
        exact ⟨x, Graph.mem_inverse_iff.mpr hx⟩

/-- The range of the inverse is the domain of the original graph. -/
theorem range_inverse [SetModel X] (G : Graph X Y) :
    π₂ G.inverse = π₁ G := by
    have h := domain_inverse G.inverse
    rw [inverse_inverse] at h
    exact h.symm

/-- The inverse of `A ×ˢ B` is `B ×ˢ A`. This holds for all `A` and `B`.
Bourbaki, *Theory of Sets*, II, §3, no. 2, p. 78. -/
theorem inverse_prod [SetModel X] [SetModel Y] (A : Set X) (B : Set Y) :
    Graph.inverse (A ×ˢ B) = B ×ˢ A := by
    apply Set.ext
    intro p
    obtain ⟨y, x⟩ := p
    constructor
    . --
        intro hinv
        rw [mem_inverse_iff] at hinv
        rw [Set.mem_prod_iff] at hinv
        rw [Set.mem_prod_iff]
        exact hinv.symm
    . --
        intro hinv
        rw [Set.mem_prod_iff] at hinv
        rw [mem_inverse_iff]
        rw [Set.mem_prod_iff]
        exact hinv.symm

/-- Taking inverses preserves and reflects inclusion. -/
theorem inverse_subset_inverse_iff {G H : Graph X Y} :
    G.inverse ⊆ H.inverse ↔ G ⊆ H := by
    constructor
    . --
        intro hsub
        rw [Set.subset_def] at hsub
        rw [Set.subset_def]
        intro pair
        let ps := Prod.swap pair
        have gg := hsub ps
        rw [mem_inverse_iff, mem_inverse_iff] at gg
        exact gg
    . --
        intro hsub
        rw [Graph.inverse, Graph.inverse]
        rw [productSymmetry]
        rw [Set.subset_def] at hsub
        rw [Set.subset_def]
        intro yx hyx
        rw [Set.mem_setOf_iff] at hyx
        let ps := Prod.swap yx
        have gg := (hsub ps) hyx
        rw [Set.mem_setOf_iff]
        exact gg

/-- Taking inverses is an order isomorphism between graphs on `X × Y` and
graphs on `Y × X`. Taking inverses in the other direction undoes it. -/
theorem inverse_order_isomorphism :
    Function.LeftInverse (inverse (X := Y) (Y := X)) (inverse (X := X) (Y := Y)) ∧
    Function.RightInverse (inverse (X := Y) (Y := X)) (inverse (X := X) (Y := Y)) ∧
    (∀ G H : Graph X Y, G.inverse ⊆ H.inverse ↔ G ⊆ H) := by
    constructor
    . --
        intro GXY
        rw [inverse_inverse]
    . --
        constructor
        . --
            intro HYX
            rw [inverse_inverse]
        . --
            intro GGXY HHXY
            constructor
            . --
                intro gsub
                rw [inverse_subset_inverse_iff] at gsub
                exact gsub
            . --
                intro gsub
                rw [inverse_subset_inverse_iff]
                exact gsub

/-- The inverse of a union is the union of the inverses. -/
theorem inverse_union (G H : Graph X Y) :
    (G ∪ H).inverse = G.inverse ∪ H.inverse := by
    apply Set.ext
    intro yx
    constructor
    . --
        intro inU
        rw [Set.mem_union_iff]
        rw [inverse] at inU
        rw [Set.mem_setOf_iff, Set.mem_union_iff] at inU
        rcases inU with lhs | rhs
        . --
            rw [inverse, Set.mem_setOf_iff]
            left
            exact lhs
        . --
            rw [inverse, inverse, Set.mem_setOf_iff, Set.mem_setOf_iff]
            right
            exact rhs
    . --
        intro inUin
        rw [Set.mem_union_iff] at inUin
        rw [inverse, Set.mem_setOf_iff, Set.mem_union_iff]
        rw [Graph.inverse, Graph.inverse] at inUin
        rcases inUin with lhs | rhs
        . --
            left
            rw [Set.mem_setOf_iff] at lhs
            exact lhs
        . --
            right
            rw [Set.mem_setOf_iff] at rhs
            exact rhs

/-- The inverse of an intersection is the intersection of the inverses. -/
theorem inverse_inter (G H : Graph X Y) :
    (G ∩ H).inverse = G.inverse ∩ H.inverse := by
    apply Set.ext
    intro p
    rcases p with ⟨y, x⟩
    simp only [mem_inverse_iff, Set.mem_inter_iff]

/-- The inverse of a difference is the difference of the inverses. -/
theorem inverse_sdiff (G H : Graph X Y) :
    (G \ H).inverse = G.inverse \ H.inverse := by
    apply Set.ext
    intro p
    rcases p with ⟨y, x⟩
    simp only [mem_inverse_iff, Set.mem_sdiff_iff]

end Inverse

-- Images, preimages, sections and fibers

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

-- Composition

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

section Restrictions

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

end Restrictions

section Kernels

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

end Kernels

end Graph
end Aim
