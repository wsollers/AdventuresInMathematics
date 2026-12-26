/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Idempotent elements

Bourbaki, *Algebra I*, I, §1, no. 4, Example 2, p. 7: `h` is idempotent when
`h ⊤ h = h`, which says that the subset `{h}` is stable.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `a` is idempotent: composing it with itself gives `a`. -/
def IsIdempotent {X : Type u} (op : BinaryOperation X) (a : X) : Prop :=
    op a a = a

end BinaryOperation

end Aim
