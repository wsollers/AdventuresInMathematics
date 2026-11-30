/-!
# Leibniz equality

Two objects are equal when every property of the first holds of the second.
The certificate that this satisfies `Identity` is in `Satisfies/Identity.lean`.
-/

namespace Aim

universe u

/-- Two objects are Leibniz-equal when every property of one holds of the other. -/
def LeibnizEq {X : Type u} (x y : X) : Prop :=
  ∀ P : X → Prop, P x → P y

end Aim
