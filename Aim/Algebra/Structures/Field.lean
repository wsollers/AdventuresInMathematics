/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Group
import Aim.Algebra.Arithmetic.Subtraction.Basic
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.OrderTheory.Orders.TotalOrder
import Aim.OrderTheory.Orders.LinearOrder
import Aim.OrderTheory.MinMax
import Aim.OrderTheory.Bounds.Completeness

/-!
# Fields

The noun `Field` and its adjectives: an ordered field and a complete ordered
field. Each is a bundle of the law classes in `Aim/Algebra/Laws/`, so Lean
generates the projection instances automatically.

* `Field`: the field axioms, with division as the derived operation
  `a * b⁻¹`. Subtraction, `a + -b`, is the subtraction of a group
  (`Aim/Algebra/Structures/Group.lean`). A field has it because it is an
  abelian group under `+`, and that is declared here, straight after the
  class, so that every file that has a field can write `a - b`.
* `OrderedField`: a field with a compatible total order and decidable
  comparison, with absolute value as a derived operation.
* `CompleteOrderedField`: an ordered field that is order complete. This is
  the axiomatic interface for the real numbers. Order completeness itself is
  a property of the order and is defined in `Aim/OrderTheory/Bounds/Completeness.lean`.

The lemmas derived from these axioms are in `Aim/Algebra/Theorems/`.

This file imports `Aim/Algebra/Arithmetic/Subtraction/Basic.lean` and
`Aim/Algebra/Arithmetic/Division/Basic.lean`, the theorem files a structure
file imports. A field is given the identity on the left
and the inverse on the right; a group asks for both sides, and the other
two are the instances proved there from commutativity.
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
      IsAddAssoc F, IsAddComm F, IsZeroAdd F, IsAddNegCancel F,
      IsMulAssoc F, IsMulComm F, IsOneMul F, IsMulInvCancel F,
      IsMulAdd F

/-- Every field is nonempty, witnessed by zero. -/
instance {F : Type u} [Field F] : Nonempty F :=
  ⟨0⟩

-- ## A field is an abelian group under `+`

/-- A field is an abelian group under `+`. No law is written here. Four are
axioms of `Field`: associativity, commutativity, the identity on the left
and the inverse on the right. The identity on the right and the inverse on
the left are instances proved from those in `Arithmetic/`. The
`+`, the `0` and the `-a` of the group are the field's own.

This instance is also what gives a field its subtraction: `a - b` is the
subtraction of the group, `a + -b`. -/
instance {F : Type u} [Field F] : AddCommGroup F :=
  { }

-- ## Division, the derived operation

/-- Division, defined as multiplication by the inverse. -/
instance {F : Type u} [Field F] : Div F :=
  ⟨fun a b => a * b⁻¹⟩

instance {F : Type u} [Field F] : IsDivEqMulInv F := ⟨fun _ _ => rfl⟩

-- ## The ordered-field bundle

/-- A field equipped with a compatible total order and decidable comparison. -/
class OrderedField (F : Type u)
    extends Field F, TotalOrder F, LEDecidable F,
      IsAddLEAddLeft F, IsMulPos F

/-- The order of an ordered field is a linear order: total, with `a ≤ b`
decided. Both are parents of `OrderedField`, so no law is written here. -/
instance {F : Type u} [OrderedField F] : LinearOrder F :=
  { }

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
class CompleteOrderedField (F : Type u) [SetModel F]
    extends OrderedField F, IsOrderComplete F

end Aim
