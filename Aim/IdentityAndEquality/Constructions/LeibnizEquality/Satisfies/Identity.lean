import Aim.IdentityAndEquality.Interface.Identity
import Aim.IdentityAndEquality.Constructions.LeibnizEquality.LeibnizEquality

/-!
# Leibniz Equality Satisfies Identity
-/

namespace Aim

universe u

/-- Leibniz equality satisfies the project identity interface. -/
instance {X : Type u} : Identity (@LeibnizEq X) where
  leibniz := by
   unfold LeibnizLaw
   intro x y
   constructor
   . -- (⇒) Leibniz equality gives both directions of the law
    intro hleib
    constructor
    . -- P y gives P x
      intro P
      have himp := hleib P
      intro hPy
      have hImp : P y → P x :=
        hleib (fun z => P z → P x) (fun hPx => hPx)
      have hPx := hImp hPy
      exact hPx
    . -- P x gives P y
      intro P hPx
      have himp := hleib P
      have hImp : P y → P x :=
        hleib (fun z => P z → P x) (fun hPx => hPx)
      have hPy := himp hPx
      exact hPy
   . -- (⇐) the second direction is Leibniz equality
    intro hboth
    intro P
    intro hPx
    obtain ⟨hback,hfwd⟩ := hboth
    have himp := hfwd P
    have hPy := himp hPx
    exact hPy

end Aim
