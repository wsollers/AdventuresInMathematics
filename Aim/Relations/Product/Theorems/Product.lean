import Aim.Relations.Product.Product

namespace Aim

universe u v

/-- Applying the symmetry of the product in both directions recovers the pair. -/
theorem productSymmetry_twice {X : Type u} {Y : Type v} (p : X × Y) :
    productSymmetry (productSymmetry p) = p := by
    apply Prod.swap_swap

/-- On a square product, the fixed points of the symmetry form the diagonal. -/
theorem productSymmetry_eq_self_iff {X : Type u} (p : X × X) :
    productSymmetry p = p ↔ p.1 = p.2 := by
    obtain ⟨first, second⟩ := p
    change (second, first) = (first, second) ↔ first = second
    constructor
    . -- (⇒) equal pairs have equal second coordinates
        intro swap_eq_pair
        have first_eq_second : first = second := congrArg Prod.snd swap_eq_pair
        exact first_eq_second
    . -- (⇐) replace first by second
        intro first_eq_second
        rw [first_eq_second]

end Aim
