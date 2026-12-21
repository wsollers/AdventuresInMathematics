import Aim.SetTheory.SetInterface

/-! # Selecting a certified set representation

A selector packages the data needed to interpret `Set X` in the universe of
`X`. It adds no laws to the contract. Formal satisfaction of a first-order
theory belongs to the later model theory development.
-/

namespace Aim

universe u

/-- The chosen representation, its membership relation and its certificate. -/
class SetModel (X : Type u) where
  carrier : Type u
  membership : Membership X carrier
  cert : @SetInterface X carrier membership

end Aim
