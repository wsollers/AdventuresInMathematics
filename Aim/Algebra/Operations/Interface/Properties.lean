/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.IdentityElement
import Aim.Algebra.Elements.Interface.AbsorbingElement
import Aim.Algebra.Elements.Interface.CancellableElement
import Aim.Algebra.Elements.Interface.IdempotentElement
import Aim.Algebra.Elements.Interface.InvertibleElement

/-!
# Properties of a binary operation

For a fixed `op : BinaryOperation X`, the properties below refer to that
operation on `X`. The left and right columns refer to the position of the
specified element in `op a b`.

| Property | Left | Right | Two-sided |
| --- | --- | --- | --- |
| Identity element | `IsLeftIdentity` | `IsRightIdentity` | `IsIdentity` |
| Absorbing element | `IsLeftAbsorbing` | `IsRightAbsorbing` | `IsAbsorbing` |
| Cancellable (regular) element | `IsLeftCancellable` | `IsRightCancellable` | `IsCancellable` |
| Cancellative operation | `LeftCancellative` | `RightCancellative` | `Cancellative` |
| Specified inverse | `IsLeftInverse` | `IsRightInverse` | `IsInverse` |
| Invertible element | `IsLeftInvertible` | `IsRightInvertible` | `IsInvertible` |
| Specified unary inverse operation | `IsLeftInverseOperation` | `IsRightInverseOperation` | `IsInverseOperation` |

`Associative` and `Commutative` concern the whole operation. `IsIdempotent`
concerns a particular element. An inverse law names an element `e` relative
to which the inverse equations hold. An identity certificate for `e` is
separate.
-/

namespace Aim.BinaryOperation

universe u

/-- The operation is associative: `op (op a b) c = op a (op b c)`. -/
def Associative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a b c : X, op (op a b) c = op a (op b c)

/-- The operation is commutative: `op a b = op b a`. -/
def Commutative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a b : X, op a b = op b a

/-- The operation has an identity. -/
def HasIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ e : X, op.IsIdentity e

/-- The operation has a left identity element. -/
def HasLeftIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ e : X, op.IsLeftIdentity e

/-- The operation has a right identity element. -/
def HasRightIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ e : X, op.IsRightIdentity e

/-- The operation has a left absorbing element. -/
def HasLeftAbsorbing {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ z : X, op.IsLeftAbsorbing z

/-- The operation has a right absorbing element. -/
def HasRightAbsorbing {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ z : X, op.IsRightAbsorbing z

/-- The operation has a two-sided absorbing element. -/
def HasAbsorbing {X : Type u} (op : BinaryOperation X) : Prop :=
    ∃ z : X, op.IsAbsorbing z

/-- Every element can be cancelled when it is the first input. -/
def LeftCancellative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a : X, op.IsLeftCancellable a

/-- Every element can be cancelled when it is the second input. -/
def RightCancellative {X : Type u} (op : BinaryOperation X) : Prop :=
    ∀ a : X, op.IsRightCancellable a

/-- The operation is cancellative on both sides. -/
def Cancellative {X : Type u} (op : BinaryOperation X) : Prop :=
    op.LeftCancellative ∧ op.RightCancellative

/-- `inv` gives a left inverse of each element relative to `e`. -/
def IsLeftInverseOperation {X : Type u} (op : BinaryOperation X) (e : X)
    (inv : X → X) : Prop :=
    ∀ a : X, op.IsLeftInverse e (inv a) a

/-- `inv` gives a right inverse of each element relative to `e`. -/
def IsRightInverseOperation {X : Type u} (op : BinaryOperation X) (e : X)
    (inv : X → X) : Prop :=
    ∀ a : X, op.IsRightInverse e (inv a) a

/-- `inv` gives a two-sided inverse of each element relative to `e`. -/
def IsInverseOperation {X : Type u} (op : BinaryOperation X) (e : X)
    (inv : X → X) : Prop :=
    op.IsLeftInverseOperation e inv ∧ op.IsRightInverseOperation e inv

end Aim.BinaryOperation
