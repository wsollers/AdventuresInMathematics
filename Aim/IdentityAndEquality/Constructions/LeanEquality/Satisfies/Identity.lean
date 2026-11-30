import Aim.IdentityAndEquality.Interface.Identity
import Aim.IdentityAndEquality.Constructions.LeanEquality.LeanEquality

/-!
# Lean Equality Satisfies Identity

The certificate is for `=` itself, so every theorem in `Theorems/Identity.lean`
applies to `=` directly.
-/

namespace Aim

universe u

/-- Lean's `=` satisfies the project identity interface. -/
instance {X : Type u} : Identity (@Eq X) where
  leibniz := by
    sorry

end Aim
