import Aim.SetTheory.Interface.OrderedPairInterface
import Aim.SetTheory.Constructions.LeanPair.LeanPair

/-!
# Lean's Ordered Pair Satisfies the Ordered Pair Interface

The pairing is `(a, b)` and the law is `orderedPair_eq_iff`.
-/

namespace Aim

universe u v

/-- Lean's ordered pair supplies the ordered pair contract. -/
instance {X : Type u} {Y : Type v} : OrderedPairInterface X Y (X × Y) where
  pair := Prod.mk
  pair_eq_pair_iff := by
    intro a c b d
    exact orderedPair_eq_iff

end Aim
