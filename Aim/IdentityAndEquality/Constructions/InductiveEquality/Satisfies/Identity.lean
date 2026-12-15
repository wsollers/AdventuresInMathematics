import Aim.IdentityAndEquality.Interface.Identity
import Aim.IdentityAndEquality.Constructions.InductiveEquality.InductiveEquality

/-!
# Inductive Equality Satisfies Identity
-/

namespace Aim

universe u

/-- Inductive equality satisfies the project identity interface. -/
instance {X : Type u} : Identity (@InductiveEq X) where
  leibniz := by
    intro x y
    constructor
    · -- (⇒) identical elements have the same properties
      intro h
      cases h
      constructor <;> intro P hP <;> exact hP
    · -- (⇐) apply the second direction to the property InductiveEq x
      rintro ⟨hyx, hxy⟩
      exact hxy (fun z => InductiveEq x z) (InductiveEq.refl x)

end Aim
