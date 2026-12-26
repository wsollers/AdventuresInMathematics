import Aim.Relations.Product.Product

namespace Aim

universe u v

/-- Applying the symmetry of the product in both directions recovers the pair. -/
theorem productSymmetry_twice {X : Type u} {Y : Type v} (p : X × Y) :
    productSymmetry (productSymmetry p) = p := by
    sorry

/-- On a square product, the fixed points of the symmetry form the diagonal. -/
theorem productSymmetry_eq_self_iff {X : Type u} (p : X × X) :
    productSymmetry p = p ↔ p.1 = p.2 := by
    sorry

end Aim
