import Aim.SetTheory.OrderedPairInterface
import Aim.SetTheory.Constructions.KuratowskiPair.KuratowskiPair

/-!
# The Kuratowski Pair Satisfies the Ordered Pair Interface

The pairing is `Set.kuratowskiPair` and the law is
`Set.kuratowskiPair_eq_iff`. Both terms have one type `X`, and the pairs
belong to `Collection X`.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X] [SetModel (Set X)]

/-- The Kuratowski pair supplies the ordered pair contract. -/
instance : OrderedPairInterface X X (Collection X) where
  pair := Set.kuratowskiPair
  pair_eq_pair_iff := by
    intro a c b d
    exact Set.kuratowskiPair_eq_iff

end Aim
