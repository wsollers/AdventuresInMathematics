import Aim.Algebra.Structures.BareSet
import Aim.SetTheory.Predicates

namespace Aim

universe u

/-- A pointed set is a bare set with a distinguished element of its carrier. -/
structure PointedSet (X : Type u) [SetModel X] where
    carrier : BareSet X
    distinguishedElement : carrier.Elements

namespace PointedSet

/-- The elements of the underlying set. -/
abbrev Elements {X : Type u} [SetModel X] (S : PointedSet X) : Type u :=
    S.carrier.Elements

/-- The diagonal is independent of the choice of distinguished element. -/
abbrev id {X : Type u} [SetModel X] [SetModel (X × X)] (S : PointedSet X) : Relation X X :=
    S.carrier.id

-- ## The distinguished element

/-- The distinguished element belongs to the carrier. -/
theorem distinguishedElement_mem {X : Type u} [SetModel X] (S : PointedSet X) :
    S.distinguishedElement.val ∈ S.carrier := by
    sorry

/-- The identity relation relates the distinguished element to itself. -/
theorem distinguishedElement_mem_id {X : Type u} [SetModel X] [SetModel (X × X)]
    (S : PointedSet X) :
    (S.distinguishedElement.val, S.distinguishedElement.val) ∈ S.id := by
    sorry

-- ## Nonemptiness

/-- The carrier of a pointed set has an element. -/
theorem carrier_nonempty {X : Type u} [SetModel X] (S : PointedSet X) :
    S.carrier.Nonempty := by
    sorry

/-- The type of elements of a pointed set is inhabited. -/
theorem elements_nonempty {X : Type u} [SetModel X] (S : PointedSet X) :
    Nonempty S.Elements := by
    sorry

/-- The ambient type of a pointed set is nonempty. -/
theorem nonempty {X : Type u} [SetModel X] (S : PointedSet X) :
    Nonempty X := by
    sorry

/-- The carrier of a pointed set differs from the empty set. -/
theorem carrier_ne_empty {X : Type u} [SetModel X] (S : PointedSet X) :
    S.carrier ≠ ∅ := by
    sorry

-- ## Equality

/-- Pointed sets with equal carriers and equal distinguished values are equal. -/
theorem ext {X : Type u} [SetModel X] {S T : PointedSet X}
    (h : S.carrier = T.carrier)
    (he : S.distinguishedElement.val = T.distinguishedElement.val) : S = T := by
    sorry

/-- Equality of pointed sets is equivalent to equality of their carriers
and equality of their distinguished values in X. -/
theorem ext_iff {X : Type u} [SetModel X] {S T : PointedSet X} :
    S = T ↔ S.carrier = T.carrier ∧
        S.distinguishedElement.val = T.distinguishedElement.val := by
    sorry

-- ## Existence

/-- A bare set admits a distinguished element exactly when its carrier is nonempty. -/
theorem exists_iff {X : Type u} [SetModel X] (S : BareSet X) :
    (∃ T : PointedSet X, T.carrier = S) ↔ S ≠ ∅ := by
    sorry

end PointedSet

section Examples

-- The empty set admits no choice of distinguished element.
example {X : Type u} [SetModel X] :
    ¬ ∃ S : PointedSet X, S.carrier = ∅ := by
    sorry

-- A singleton admits exactly one choice of distinguished element.
example {X : Type u} [SetModel X] (a : X) :
    ∃ S : PointedSet X, S.carrier = {a} ∧
        ∀ T : PointedSet X, T.carrier = {a} → T = S := by
    sorry

-- The same two binary digits give distinct pointed sets by choosing 0 or 1.
example :
    ∃ S T : PointedSet Nat, S.carrier = {0, 1} ∧ S.carrier = T.carrier ∧
        S.distinguishedElement.val = 0 ∧ T.distinguishedElement.val = 1 ∧ S ≠ T := by
    sorry

-- Every nonempty bare set can be given a distinguished element.
example {X : Type u} [SetModel X] (S : BareSet X) (h : S.Nonempty) :
    ∃ T : PointedSet X, T.carrier = S := by
    sorry

end Examples

end Aim
