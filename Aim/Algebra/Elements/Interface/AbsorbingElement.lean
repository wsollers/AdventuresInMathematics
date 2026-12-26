/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Absorbing elements

An element is absorbing when composing it with any element gives it back.
Howie, *Fundamentals of Semigroup Theory*, §1.1, p. 2, calls it a zero
element. That word is not used here, because the identity of an additive law
is also called zero.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `z` is a left absorbing element of the operation: `op z a = z` for
every `a`. -/
def IsLeftAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    ∀ a : X, op z a = z

/-- `z` is a right absorbing element of the operation: `op a z = z` for
every `a`. -/
def IsRightAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    ∀ a : X, op a z = z

/-- `z` is an absorbing element of the operation: a left absorbing element
and a right absorbing element. -/
def IsAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
    op.IsLeftAbsorbing z ∧ op.IsRightAbsorbing z

end BinaryOperation

end Aim
