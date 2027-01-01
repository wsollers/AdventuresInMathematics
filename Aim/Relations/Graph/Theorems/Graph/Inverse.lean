import Aim.Relations.Product.Theorems.Product
import Aim.Relations.Graph.Theorems.Graph.DomainRange

/-! # The symmetry of the product and the inverse of a graph -/

namespace Aim
namespace Graph

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]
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

end Graph
end Aim
