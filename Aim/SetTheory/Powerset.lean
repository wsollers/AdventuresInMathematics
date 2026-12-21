import Aim.SetTheory.Collection

/-!
# Power sets

The power set of `S` is the collection of all subsets of `S`. It is defined by
set-builder from inclusion, like every other set operation.

A power set is a collection, so the union and intersection of a collection
(`⋃₀`, `⋂₀`) apply to it, and a power set has a power set of its own.
-/

namespace Aim

universe u

variable {X : Type u} [SetModel X] [SetModel (Set X)]

namespace Set

/-- The power set of `S`: the collection of all subsets of `S`. -/
def powerset (S : Set X) : Collection X :=
  {T | T ⊆ S}

end Set

/-- Power set: `𝒫 S` is `Set.powerset S`. It binds as `⋃₀` and `⋂₀` do, so
`⋃₀ 𝒫 S` and `𝒫 ⋃₀ C` need no parentheses. -/
scoped prefix:110 "𝒫 " => Set.powerset

end Aim
