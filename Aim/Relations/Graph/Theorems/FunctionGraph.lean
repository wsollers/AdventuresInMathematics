import Aim.SetTheory.Predicates
import Aim.Relations.Graph.Interface.FunctionGraph
import Aim.Relations.Graph.Theorems.Composition

/-!
# Properties of function graphs

The inverse exchanges the roles of inputs and outputs. The projection,
section and fiber tests below can be used without constructing an inverse.
-/

namespace Aim
namespace Graph

universe u v w

variable {X : Type u} {Y : Type v} [SetModel (X × Y)] {G : Graph X Y}

section Inverse

variable [SetModel (Y × X)]

theorem total_iff_inverse_surjective : G.Total ↔ G.inverse.Surjective := by
    sorry

theorem surjective_iff_inverse_total : G.Surjective ↔ G.inverse.Total := by
    sorry

theorem singleValued_iff_inverse_injective : G.SingleValued ↔ G.inverse.Injective := by
    sorry

theorem injective_iff_inverse_singleValued : G.Injective ↔ G.inverse.SingleValued := by
    sorry

theorem bijective_iff_inverse_bijective : G.Bijective ↔ G.inverse.Bijective := by
    sorry

theorem totalOn_iff_inverse_surjectiveOn [SetModel X] {A : Set X} :
    G.TotalOn A ↔ G.inverse.SurjectiveOn A := by
    sorry

theorem surjectiveOn_iff_inverse_totalOn [SetModel Y] {B : Set Y} :
    G.SurjectiveOn B ↔ G.inverse.TotalOn B := by
    sorry

/-- A bijective graph gives exactly one output in each direction. -/
theorem bijective_iff_total_singleValued_both_ways :
    G.Bijective ↔ (G.Total ∧ G.SingleValued) ∧ (G.inverse.Total ∧ G.inverse.SingleValued) := by
    sorry

end Inverse

section Projections

theorem totalOn_iff_subset_domain [SetModel X] {A : Set X} : G.TotalOn A ↔ A ⊆ G.domain := by
    sorry

theorem surjectiveOn_iff_subset_range [SetModel Y] {B : Set Y} :
    G.SurjectiveOn B ↔ B ⊆ G.range := by
    sorry

theorem totalOn_univ_iff [SetModel X] : G.TotalOn Set.univ ↔ G.Total := by
    sorry

theorem surjectiveOn_univ_iff [SetModel Y] : G.SurjectiveOn Set.univ ↔ G.Surjective := by
    sorry

theorem total_iff_domain_eq_univ [SetModel X] : G.Total ↔ G.domain = Set.univ := by
    sorry

theorem surjective_iff_range_eq_univ [SetModel Y] : G.Surjective ↔ G.range = Set.univ := by
    sorry

end Projections

section SectionsAndFibers

theorem total_iff_sections_nonempty [SetModel Y] :
    G.Total ↔ ∀ x, (G.sectionAt x).Nonempty := by
    sorry

theorem surjective_iff_fibers_nonempty [SetModel X] :
    G.Surjective ↔ ∀ y, (G.fiber y).Nonempty := by
    sorry

theorem singleValued_iff_sections_atMostOne [SetModel Y] :
    G.SingleValued ↔ ∀ x y z, y ∈ G.sectionAt x → z ∈ G.sectionAt x → y = z := by
    sorry

theorem injective_iff_fibers_atMostOne [SetModel X] :
    G.Injective ↔ ∀ y x z, x ∈ G.fiber y → z ∈ G.fiber y → x = z := by
    sorry

theorem bijective_iff_sections_fibers_singleton [SetModel X] [SetModel Y] :
    G.Bijective ↔ (∀ x, ∃ y, G.sectionAt x = {y}) ∧ (∀ y, ∃ x, G.fiber y = {x}) := by
    sorry

end SectionsAndFibers

section Diagonal

variable [SetModel (Y × X)]

-- Returning to the input side through a common output.
theorem total_iff_diagonal_subset_inverse_comp [SetModel X] [SetModel (X × X)] :
    G.Total ↔ diagonal Set.univ ⊆ G.inverse.comp G := by
    sorry

theorem injective_iff_inverse_comp_subset_diagonal [SetModel X] [SetModel (X × X)] :
    G.Injective ↔ G.inverse.comp G ⊆ diagonal Set.univ := by
    sorry

-- Returning to the output side through a common input.
theorem surjective_iff_diagonal_subset_comp_inverse [SetModel Y] [SetModel (Y × Y)] :
    G.Surjective ↔ diagonal Set.univ ⊆ G.comp G.inverse := by
    sorry

theorem singleValued_iff_comp_inverse_subset_diagonal [SetModel Y] [SetModel (Y × Y)] :
    G.SingleValued ↔ G.comp G.inverse ⊆ diagonal Set.univ := by
    sorry

theorem bijective_iff_composites_eq_diagonals [SetModel X] [SetModel Y]
    [SetModel (X × X)] [SetModel (Y × Y)] :
    G.Bijective ↔ G.inverse.comp G = diagonal Set.univ ∧
        G.comp G.inverse = diagonal Set.univ := by
    sorry

end Diagonal

section Composition

variable {Z : Type w} [SetModel (Y × Z)] [SetModel (X × Z)] {H : Graph Y Z}

theorem Total.comp (hH : H.Total) (hG : G.Total) : (H.comp G).Total := by
    sorry

theorem SingleValued.comp (hH : H.SingleValued) (hG : G.SingleValued) : (H.comp G).SingleValued := by
    sorry

theorem Surjective.comp (hH : H.Surjective) (hG : G.Surjective) : (H.comp G).Surjective := by
    sorry

theorem Injective.comp (hH : H.Injective) (hG : G.Injective) : (H.comp G).Injective := by
    sorry

theorem Bijective.comp (hH : H.Bijective) (hG : G.Bijective) : (H.comp G).Bijective := by
    sorry

end Composition

/-- For each input there is an output, and every other output equals it. -/
theorem total_and_singleValued_iff_existsUnique :
    G.Total ∧ G.SingleValued ↔
        ∀ x : X, ∃ y : Y, (x, y) ∈ G ∧ ∀ z : Y, (x, z) ∈ G → z = y := by
    sorry

section FunctionGraphs

variable [SetModel X] [SetModel Y] {A : Set X} {B : Set Y}

theorem isFunctionGraph_iff :
    G.IsFunctionGraph A B ↔ G ⊆ A ×ˢ B ∧ G.TotalOn A ∧ G.SingleValued := by
    sorry

/-- The source is the domain. The target need only contain the range. -/
theorem isFunctionGraph_iff_domain_range_singleValued :
    G.IsFunctionGraph A B ↔ G.domain = A ∧ G.range ⊆ B ∧ G.SingleValued := by
    sorry

theorem isFunctionGraph_univ_iff :
    G.IsFunctionGraph Set.univ Set.univ ↔ G.Total ∧ G.SingleValued := by
    sorry

theorem bijectiveOn_univ_iff :
    G.BijectiveOn Set.univ Set.univ ↔ G.Bijective := by
    sorry

/-- When the forward graph defines a function, exactly these two further
conditions make the inverse a function graph from `B` to `A`. -/
theorem IsFunctionGraph.inverse_iff [SetModel (Y × X)] (h : G.IsFunctionGraph A B) :
    G.inverse.IsFunctionGraph B A ↔ G.Injective ∧ G.SurjectiveOn B := by
    sorry

theorem bijectiveOn_iff_function_graphs [SetModel (Y × X)] :
    G.BijectiveOn A B ↔ G.IsFunctionGraph A B ∧ G.inverse.IsFunctionGraph B A := by
    sorry

theorem bijectiveOn_iff_inverse_bijectiveOn [SetModel (Y × X)] :
    G.BijectiveOn A B ↔ G.inverse.BijectiveOn B A := by
    sorry

/-- A bijection from `A` onto `B` recovers every subset of its source. -/
theorem BijectiveOn.preimage_image (h : G.BijectiveOn A B) {S : Set X} (hS : S ⊆ A) :
    G.preimage (G.image S) = S := by
    sorry

/-- A bijection from `A` onto `B` recovers every subset of its target. -/
theorem BijectiveOn.image_preimage (h : G.BijectiveOn A B) {T : Set Y} (hT : T ⊆ B) :
    G.image (G.preimage T) = T := by
    sorry

theorem Bijective.preimage_image (h : G.Bijective) (S : Set X) :
    G.preimage (G.image S) = S := by
    sorry

theorem Bijective.image_preimage (h : G.Bijective) (T : Set Y) :
    G.image (G.preimage T) = T := by
    sorry

/-- For a bijection, image and preimage are mutually inverse maps
between the sets of subsets of `X` and `Y`. -/
theorem Bijective.image_preimage_inverse (h : G.Bijective) :
    Function.LeftInverse G.preimage G.image ∧ Function.RightInverse G.preimage G.image := by
    sorry

end FunctionGraphs

section SingleValued

/-- In a single-valued graph, two pairs with the same first coordinate are
equal: an input has one output. -/
theorem SingleValued.eq_of_fst_eq (G_singleValued : G.SingleValued) {p q : X × Y}
    (p_mem_G : p ∈ G) (q_mem_G : q ∈ G) (fst_eq : p.1 = q.1) : p = q := by
    have q_mem : (p.1, q.2) ∈ G := by
        simpa only [fst_eq] using q_mem_G
    have snd_eq := G_singleValued p.1 p.2 q.2 p_mem_G q_mem
    exact Prod.ext fst_eq snd_eq

end SingleValued

end Graph
end Aim
