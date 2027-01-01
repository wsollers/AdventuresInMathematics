import Aim.Relations.Graph.Theorems.Graph.GraphAggregator

/-! # Diagonals and composition of graphs -/

namespace Aim
namespace Graph

universe u v w t

variable {X : Type u} {Y : Type v}

section Diagonal

variable [SetModel X] [SetModel (X × X)]

theorem mem_diagonal_iff {A : Set X} {x y : X} : (x, y) ∈ diagonal A ↔ x ∈ A ∧ x = y := by
    rw [diagonal]
    rw [Set.mem_setOf_iff]

theorem domain_diagonal (A : Set X) : (diagonal A).domain = A := by
    apply Set.ext
    intro x
    constructor
    . --
        intro ha
        rw [domain] at ha
        rw [diagonal] at ha



        sorry
    . --
        intro hx
        sorry

theorem range_diagonal (A : Set X) : (diagonal A).range = A := by
    sorry

theorem inverse_diagonal (A : Set X) : (diagonal A).inverse = diagonal A := by
    sorry

theorem diagonal_subset_prod (A : Set X) : diagonal A ⊆ A ×ˢ A := by
    sorry

end Diagonal

variable [SetModel (X × Y)]

theorem inverse_subset_prod [SetModel X] [SetModel Y] [SetModel (Y × X)]
    {G : Graph X Y} {A : Set X} {B : Set Y} (h : G ⊆ A ×ˢ B) :
    G.inverse ⊆ B ×ˢ A := by
    sorry

/-- The diagonal acts as a right identity if it covers every input of `G`. -/
theorem comp_diagonal [SetModel X] [SetModel (X × X)] (G : Graph X Y)
    {A : Set X} (h : G.domain ⊆ A) : G.comp (diagonal A) = G := by
    sorry

/-- The diagonal acts as a left identity if it covers every output of `G`. -/
theorem diagonal_comp [SetModel Y] [SetModel (Y × Y)] (G : Graph X Y)
    {B : Set Y} (h : G.range ⊆ B) : (diagonal B).comp G = G := by
    sorry

theorem comp_diagonal_univ [SetModel X] [SetModel (X × X)] (G : Graph X Y) :
    G.comp (diagonal Set.univ) = G := by
    sorry

theorem diagonal_univ_comp [SetModel Y] [SetModel (Y × Y)] (G : Graph X Y) :
    (diagonal Set.univ).comp G = G := by
    sorry

variable {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)]

theorem comp_subset_prod [SetModel X] [SetModel Y] [SetModel Z]
    {G : Graph X Y} {H : Graph Y Z} {A : Set X} {B : Set Y} {C : Set Z}
    (hH : H ⊆ B ×ˢ C) (hG : G ⊆ A ×ˢ B) : H.comp G ⊆ A ×ˢ C := by
    sorry

/-- Composition preserves inclusion in both factors. Bourbaki, *Theory of
Sets*, II, §3, no. 3, p. 80. -/
theorem comp_mono {G G' : Graph X Y} {H H' : Graph Y Z}
    (hH : H ⊆ H') (hG : G ⊆ G') : H.comp G ⊆ H'.comp G' := by
    sorry

/-- Reversing a composite reverses the order of its factors. Bourbaki,
*Theory of Sets*, II, §3, no. 3, Proposition 3, p. 79. -/
theorem inverse_comp [SetModel (Z × X)] [SetModel (Z × Y)] [SetModel (Y × X)]
    (H : Graph Y Z) (G : Graph X Y) :
    (H.comp G).inverse = G.inverse.comp H.inverse := by
    sorry

/-- Both parenthesizations follow `G`, then `H`, then `K`. Bourbaki,
*Theory of Sets*, II, §3, no. 3, Proposition 4, p. 79. -/
theorem comp_assoc {W : Type t} [SetModel (Z × W)] [SetModel (Y × W)] [SetModel (X × W)]
    (K : Graph Z W) (H : Graph Y Z) (G : Graph X Y) :
    K.comp (H.comp G) = (K.comp H).comp G := by
    sorry

end Graph
end Aim
