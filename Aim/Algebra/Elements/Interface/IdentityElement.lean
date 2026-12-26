/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.BinaryOperation

/-!
# Identity elements

Bourbaki, *Algebra I*, I, §2, no. 1, Definition 1, p. 12: `e` is an identity
element of a law when `e ⊤ x = x ⊤ e = x` for every `x`. "Neutral element" is
another name for the same notion.

An identity of an additive law is written `0`, and of a multiplicative law
`1`. Bourbaki calls the second the unit element, or unit (p. 14). Other books
use "unit" for an invertible element, so the word is not used here.

The predicates take the operation and the element, and the element stays a
separate entry of a tuple: `(N, 0, +)` lists `0`, and `op.IsIdentity 0` is the
certificate.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- `e` is a left identity of the operation: `op e a = a` for every `a`. -/
def IsLeftIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    ∀ a : X, op e a = a

/-- `e` is a right identity of the operation: `op a e = a` for every `a`. -/
def IsRightIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    ∀ a : X, op a e = a

/-- `e` is an identity of the operation: a left identity and a right
identity. -/
def IsIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
    op.IsLeftIdentity e ∧ op.IsRightIdentity e

/-- The operation has an identity. -/
def HasIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ e : X, op.IsIdentity e

end BinaryOperation

end Aim
