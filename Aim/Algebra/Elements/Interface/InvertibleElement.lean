/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Inverses and invertible elements

Bourbaki, *Algebra I*, I, §2, no. 3, Definition 6, p. 15. In a unital magma
with identity `e`, `b` is a left inverse of `a` when `b ⊤ a = e`, a right
inverse when `a ⊤ b = e`, and an inverse when it is both. `a` is left
invertible, right invertible or invertible when such an element exists.

The identity `e` is an argument. The definitions do not ask that `e` is an
identity, and each theorem that needs it says so. In `op.IsInverse e b a` the
inverse comes before the element, so it reads "`b` is an inverse of `a`".
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `b` is a left inverse of `a`: `op b a = e`. -/
def IsLeftInverse {X : Type u} (op : BinaryOperation X) (e b a : X) : Prop :=
    op b a = e

/-- `b` is a right inverse of `a`: `op a b = e`. -/
def IsRightInverse {X : Type u} (op : BinaryOperation X) (e b a : X) : Prop :=
    op a b = e

/-- `b` is an inverse of `a`: a left inverse and a right inverse. -/
def IsInverse {X : Type u} (op : BinaryOperation X) (e b a : X) : Prop :=
    op.IsLeftInverse e b a ∧ op.IsRightInverse e b a

/-- `a` is left invertible: it has a left inverse. -/
def IsLeftInvertible {X : Type u} (op : BinaryOperation X) (e a : X) : Prop :=
    ∃ b : X, op.IsLeftInverse e b a

/-- `a` is right invertible: it has a right inverse. -/
def IsRightInvertible {X : Type u} (op : BinaryOperation X) (e a : X) : Prop :=
    ∃ b : X, op.IsRightInverse e b a

/-- `a` is invertible: one element is both a left and a right inverse. -/
def IsInvertible {X : Type u} (op : BinaryOperation X) (e a : X) : Prop :=
    ∃ b : X, op.IsInverse e b a

end BinaryOperation

end Aim
