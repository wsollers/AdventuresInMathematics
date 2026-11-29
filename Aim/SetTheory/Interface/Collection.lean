import Aim.SetTheory.Interface.Set

/-!
# Collections

A collection on `X` is a set of subsets of `X`. It is an abbreviation, not a
new type: a collection is a set whose elements are sets, so membership,
inclusion, union, intersection, difference and complement of collections are
the set operations, and every set theorem applies to a collection as stated.
-/

namespace Aim

universe u

/-- A collection on `X` is a set of subsets of `X`. -/
abbrev Collection (X : Type u) : Type u :=
  Set (Set X)

namespace Collection

/-- The union of all sets in a collection: readable name for `⋃₀ C`. -/
abbrev unionAll {X : Type u} (C : Collection X) : Set X :=
  ⋃₀ C

/-- The intersection of all sets in a collection: readable name for `⋂₀ C`. -/
abbrev interAll {X : Type u} (C : Collection X) : Set X :=
  ⋂₀ C

end Collection

end Aim
