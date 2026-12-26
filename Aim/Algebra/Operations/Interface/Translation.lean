/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfComposition

/-!
# Translations

Fix one argument of a law. Bourbaki, *Algebra I*, I, §2, no. 2,
Definition 4, p. 14: left translation by `a` is the mapping `x ↦ a ⊤ x`, and
right translation by `a` is `x ↦ x ⊤ a`. Bourbaki writes them `γ_a` and `δ_a`.

They are ordinary functions, so they apply and compose as such.
`Mapping.ofLean (op.leftTranslation a)` is the mapping of the set into itself.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- Left translation by `a` sends `x` to `op a x`. -/
def leftTranslation {X : Type u} (op : BinaryOperation X) (a : X) : X → X :=
    fun x => op a x

/-- Right translation by `a` sends `x` to `op x a`. -/
def rightTranslation {X : Type u} (op : BinaryOperation X) (a : X) : X → X :=
    fun x => op x a

end BinaryOperation

end Aim
