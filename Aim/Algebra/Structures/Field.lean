/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Laws.Ordered
import Aim.OrderTheory.Orders.TotalOrder
import Aim.OrderTheory.MinMax
import Aim.OrderTheory.Bounds.Completeness

/-!
# Fields

The noun `Field` and its adjectives: an ordered field and a complete ordered
field. Each is a bundle of the law classes in `Aim/Algebra/Laws/`, so Lean
generates the projection instances automatically.

* `Field`: the field axioms, with subtraction and division as the derived
  operations `a + -b` and `a * b⁻¹`.
* `OrderedField`: a field with a compatible total order and decidable
  comparison, with absolute value as a derived operation.
* `CompleteOrderedField`: an ordered field that is order complete. This is
  the axiomatic interface for the real numbers. Order completeness itself is
  a property of the order and is defined in `Aim/OrderTheory/Bounds/Completeness.lean`.

The lemmas derived from these axioms are in `Aim/Algebra/Theorems/`.
-/

namespace Aim

universe u

-- ## The field bundle

/-- A field, presented independently of Mathlib's hierarchy.

The data parents (`Zero`, `One`, …) come first so that the `Prop` mixin
parents can find the instances they need. -/
class Field (F : Type u)
    extends Zero F, One F, Add F, Mul F, Neg F, Inv F,
      IsZeroNeOne F,
      IsAddAssoc F, IsAddComm F, IsZeroAdd F, IsAddNeg F,
      IsMulAssoc F, IsMulComm F, IsOneMul F, IsMulInvCancel F,
      IsMulAdd F

/-- Every field is nonempty, witnessed by zero. -/
instance {F : Type u} [Field F] : Nonempty F :=
  ⟨0⟩

-- ## Subtraction and division, the derived operations

/-- Subtraction, defined as addition of the negation. -/
instance {F : Type u} [Field F] : Sub F :=
  ⟨fun a b => a + -b⟩

/-- Division, defined as multiplication by the inverse. -/
instance {F : Type u} [Field F] : Div F :=
  ⟨fun a b => a * b⁻¹⟩

instance {F : Type u} [Field F] : IsSubEqAddNeg F := ⟨fun _ _ => rfl⟩
instance {F : Type u} [Field F] : IsDivEqMulInv F := ⟨fun _ _ => rfl⟩

-- ## The ordered-field bundle

/-- A field equipped with a compatible total order and decidable comparison. -/
class OrderedField (F : Type u)
    extends Field F, TotalOrder F, LEDecidable F,
      IsAddLEAddRight F, IsMulPos F

/-- Positive elements: `{ x : R // 0 < x }` (e.g. ℝ⁺). -/
def RPos (R : Type u) [Zero R] [LT R] : Type u :=
  { x : R // 0 < x }

/-- Negative elements: `{ x : R // x < 0 }` (e.g. ℝ⁻). -/
def RNeg (R : Type u) [Zero R] [LT R] : Type u :=
  { x : R // x < 0 }

/-- Non-negative elements: `{ x : R // 0 ≤ x }` (e.g. ℝ≥0, needed for metric codomains). -/
def RNonneg (R : Type u) [Zero R] [LE R] : Type u :=
  { x : R // 0 ≤ x }

-- ## Absolute value, a derived operation

/-- Absolute value: `|x| = max x (-x)`. -/
def abs {F : Type u} [OrderedField F] (x : F) : F :=
  max x (-x)

-- ## The complete-ordered-field bundle

/-- A complete ordered field. -/
class CompleteOrderedField (F : Type u)
    extends OrderedField F, IsOrderComplete F

end Aim
