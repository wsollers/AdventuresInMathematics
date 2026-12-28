/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Laws.Ordered
import Aim.Algebra.Structures.Group
import Aim.Algebra.Structures.Ring
import Aim.Algebra.Structures.Ordered
import Aim.Algebra.Theorems.Ordered
import Aim.Algebra.Arithmetic.Multiplication.Basic
import Aim.Algebra.Arithmetic.Division.Basic
import Aim.Algebra.Arithmetic.AbsoluteValue.AbsoluteValue
import Aim.OrderTheory.Orders.TotalOrder
import Aim.OrderTheory.Orders.LinearOrder
import Aim.OrderTheory.MinMax
import Aim.OrderTheory.Bounds.Completeness

/-!
# Fields

The noun `Field` and its adjectives: an ordered field and a complete ordered
field.

* `Field`: a commutative ring that is a commutative group with zero under
  `*`. It has no law of its own. Its subtraction is that of the group under
  `+`, and its division is that of the group with zero
  (`Aim/Algebra/Structures/Group.lean`).
* `OrderedField`: a field with a linear order that is a strictly ordered
  ring (`Aim/Algebra/Structures/Ordered.lean`). Its absolute value is that
  of an ordered group, `Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean`.
* `CompleteOrderedField`: an ordered field that is order complete. This is
  the axiomatic interface for the real numbers. Order completeness itself is
  a property of the order and is defined in `Aim/OrderTheory/Bounds/Completeness.lean`.

## The textbook axioms

Until 27 December 2026 `Field` listed sixteen parents: the six operations
and the ten laws of a textbook. It now extends the two structures, which
between them ask for five laws more:

| Law | A textbook proves it from | The derivation |
|---|---|---|
| `a + 0 = a` | `0 + a = a` and commutativity | `add_zero_of_add_comm` |
| `-a + a = 0` | `a + -a = 0` and commutativity | `neg_add_cancel_of_add_comm` |
| `a * 1 = a` | `1 * a = a` and commutativity | `mul_one_of_mul_comm` |
| `(a + b) * c = a * c + b * c` | distributivity from the left and commutativity | `add_mul_of_mul_comm` |
| `a * 0 = 0` and `0 * a = 0` | distributivity and the negative | `mul_zero_of_mul_add`, `zero_mul_of_mul_comm` |

Each derivation is followed by an instance, in `Aim/Algebra/Arithmetic/`.
This file imports them. So a construction of a number system proves the
textbook laws, registers each as an instance, and certifies with

    instance : Field Q := { }

Lean finds the five laws by the instances. `tests/Algebra.lean` has the
example.

The lemmas of a field are in `Aim/Algebra/Arithmetic/`, each in the folder
of its operation.
-/

namespace Aim

universe u

-- ## The field

/-- A field: a commutative ring that is a commutative group with zero under
`*`. The ring gives `+`, `0`, `-a`, `*`, `1` and their laws; the group with
zero gives `a⁻¹`, `a ≠ 0 → a * a⁻¹ = 1` and `0 ≠ 1`. The `*`, the `1` and
the `0` of the two are the same.

Mathlib's `Field` is built the same way, from `CommRing` and
`DivisionRing`. Mathlib also asks for `0⁻¹ = 0`. -/
class Field (F : Type u)
    extends CommRing F, CommGroupWithZero F

/-- Every field is nonempty, witnessed by zero. -/
instance {F : Type u} [Field F] : Nonempty F :=
  ⟨0⟩

-- ## The ordered-field bundle

/-- An ordered field: a field with a linear order that is a strictly
ordered ring. It has no law of its own.

Mathlib has no class of this name: it writes
`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`. `OrderedField F` is
those three in one class, so a statement made for the three applies to an
ordered field with no instance written.

The laws it asks for are those of `IsStrictOrderedRing`
(`Aim/Algebra/Structures/Ordered.lean`): `a ≤ b → a + c ≤ b + c`,
`a + b ≤ a + c → b ≤ c`, `0 ≤ 1`, `0 ≠ 1` and
`0 < a → b < c → a * b < a * c`. The second is found by an instance, since
a field has cancellation. Until 27 December 2026 the class asked for the
two laws of a textbook, the first of these and
`0 < a → 0 < b → 0 < a * b`. The textbook law about `*` is now derived:
`mul_pos_of_mul_lt_mul_of_pos_left`, in `Aim/Algebra/Theorems/Ordered.lean`.

A construction may still certify with the textbook's two laws. With
`Aim/Algebra/Theorems/OrderedRing.lean` imported, a field with a linear
order, `IsAddLEAddLeft` and `IsMulPos` is a strictly ordered ring, and
`instance : OrderedField Q := { }` compiles. -/
class OrderedField (F : Type u)
    extends Field F, LinearOrder F, IsStrictOrderedRing F

/-- Positive elements: `{ x : R // 0 < x }` (e.g. ℝ⁺). -/
def RPos (R : Type u) [Zero R] [LT R] : Type u :=
  { x : R // 0 < x }

/-- Negative elements: `{ x : R // x < 0 }` (e.g. ℝ⁻). -/
def RNeg (R : Type u) [Zero R] [LT R] : Type u :=
  { x : R // x < 0 }

/-- Non-negative elements: `{ x : R // 0 ≤ x }` (e.g. ℝ≥0, needed for metric codomains). -/
def RNonneg (R : Type u) [Zero R] [LE R] : Type u :=
  { x : R // 0 ≤ x }

-- ## The complete-ordered-field bundle

/-- A complete ordered field. -/
class CompleteOrderedField (F : Type u) [SetModel F]
    extends OrderedField F, IsOrderComplete F

end Aim
