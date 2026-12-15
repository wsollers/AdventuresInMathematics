import Aim.IdentityAndEquality.Interface.NumericalQuantifiers

/-!
# Numerical Quantifier Theorems

The initial relationship among Tarski's numerical quantifiers. Its proof uses
classical logic but requires no additional law of identity.
-/

namespace Aim

universe u

/-- At least two objects satisfy `P` exactly when it is not true that at most one does. -/
theorem atLeastTwo_iff_not_atMostOne {X : Type u}
    (I : X → X → Prop) (P : X → Prop) :
    AtLeastTwo I P ↔ ¬ AtMostOne I P := by
  constructor
  . -- (⇒) two different elements refute "at most one"
    intro htwo hone
    unfold AtLeastTwo at htwo
    unfold AtMostOne at hone
    unfold Different at htwo
    obtain ⟨x, y, hx, hy, hdiff⟩ := htwo
    have hident := hone x y hx hy
    exact hdiff hident
  . -- (⇐) by contradiction: if no two differ, there is at most one
    intro hnone
    classical
    apply Classical.byContradiction
    intro hnoTwo
    apply hnone
    unfold AtMostOne
    intro x y hx hy
    apply Classical.byContradiction
    intro hdiff
    have hatleast : AtLeastTwo I P := ⟨x, y, hx, hy, hdiff⟩
    exact hnoTwo hatleast

end Aim
