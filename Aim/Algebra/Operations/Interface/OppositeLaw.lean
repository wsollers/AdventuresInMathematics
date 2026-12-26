/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfComposition

/-!
# The opposite law

Bourbaki, *Algebra I*, I, §1, no. 1, Definition 2, p. 2: the law
`(x, y) ↦ y ⊤ x` is the opposite of the law `(x, y) ↦ x ⊤ y`.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The opposite law takes the two arguments in the other order. -/
def opposite {X : Type u} (op : BinaryOperation X) : LawOfComposition X :=
    fun a b => op b a

end BinaryOperation

end Aim
