import Aim.Relations.Relation.Theorems.Relation

namespace Aim

universe u

/-- The algebraic name for a set before any structure is added. -/
abbrev BareSet (X : Type u) [SetModel X] : Type u := Set X

namespace BareSet

/-- The type of elements of S. -/
def Elements {X : Type u} [SetModel X] (S : BareSet X) : Type u :=
    {x : X // x ∈ S}

/-- The identity relation on S is its diagonal. This name lives in Algebra
so that Set Theory stays independent of Relations. -/
abbrev id {X : Type u} [SetModel X] [SetModel (X × X)] (S : BareSet X) : Relation X X :=
    Relation.id S

/-- Bare sets with the same elements are equal. -/
theorem ext {X : Type u} [SetModel X] {S T : BareSet X}
    (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
    apply Set.ext
    intro x
    have hans := h x
    exact hans

end BareSet

section Examples

example : BareSet Nat := {0, 1}

example : BareSet Nat := {2, 4, 6}

end Examples

section CarrierExamples

-- The ambient type has elements even when the carrier is empty.
example : ¬ Nonempty (∅ : BareSet Nat).Elements := by
    sorry

-- The carrier consisting of the two binary digits has an element.
example : Nonempty ({0, 1} : BareSet Nat).Elements := by
    sorry

-- Both digits belong to the carrier. Which pairs lie on its diagonal?
example :
    let S : BareSet Nat := {0, 1}
    (0, 0) ∈ S.id ∧ (0, 1) ∉ S.id := by
    sorry

end CarrierExamples

end Aim
