/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.OrderedFieldPresentations
import Aim.Algebra.Theorems.OrderedRing
import Aim.OrderTheory.Orders.LinearOrder

/-!
# An ordered field given by `≤` is an ordered field

`OrderedFieldLE F` has `≤` and no `<`
(`Aim/Algebra/Structures/OrderedFieldPresentations.lean`). This file
defines `<` as `LTOfLE`, states the two laws `OrderedField` asks of it, and
assembles the certificate.

| Law `OrderedField` asks for | Statement here | From |
|---|---|---|
| reflexive, transitive, antisymmetric, total | laws of `OrderedFieldLE` | |
| `a < b ↔ a ≤ b ∧ ¬b ≤ a` | `ltOfLE_iff_le_not_le` | antisymmetry |
| `a ≤ b → a + c ≤ b + c` | a law of `OrderedFieldLE` | |
| `0 < a → 0 < b → 0 < a * b` | `ltOfLE_mul_pos` | `0 ≤ a → 0 ≤ b → 0 ≤ a * b`, and a product of nonzero elements is nonzero |

Every statement is an exercise. `ltOfLE_mul_pos` is where the law with `≤`
becomes the law with `<`. It needs "no zero divisors", so it is stated for
a commutative group with zero; it is false in a ring such as `Z × Z`.

Deciding `a ≤ b` uses classical logic, so the order is `noncomputable`.
-/

namespace Aim

universe u

-- ## Reading the definition

/-- `a` is less than `b` in the strict order defined by `≤` exactly when
`a ≤ b` and `a ≠ b`. -/
lemma ltOfLE_iff {X : Type u} [LE X] {a b : X} :
    LTOfLE a b ↔ a ≤ b ∧ a ≠ b := by
    sorry

-- ## The strict order and the order

/-- `LTOfLE` is the asymmetric part of `≤`.

  ∀ a b : X,  a < b ↔ a ≤ b ∧ ¬b ≤ a -/
proposition ltOfLE_iff_le_not_le {X : Type u} [LE X] [IsLEAntisymm X] {a b : X} :
    LTOfLE a b ↔ a ≤ b ∧ ¬b ≤ a := by
    sorry

-- ## The strict order and multiplication

/-- Where a product of elements `≥ 0` is `≥ 0` and there are no zero
divisors, a product of positive elements is positive.

  ∀ a b : X,  0 < a → 0 < b → 0 < a * b -/
proposition ltOfLE_mul_pos {X : Type u} [CommGroupWithZero X] [LE X] [IsMulNonneg X]
    {a b : X} (a_pos : LTOfLE 0 a) (b_pos : LTOfLE 0 b) :
    LTOfLE 0 (a * b) := by
    sorry

-- ## The certificate

/-- The order of an ordered field given by `≤`: `≤` is the relation it was
given, and `<` is `LTOfLE`. -/
noncomputable instance OrderedFieldLE.toLinearOrder {F : Type u} [OrderedFieldLE F] :
    LinearOrder F :=
    { le := fun a b => a ≤ b
      lt := LTOfLE
      le_refl := IsLERefl.le_refl
      le_trans := IsLETrans.le_trans
      lt_iff_le_not_le := fun _ _ => ltOfLE_iff_le_not_le
      le_antisymm := IsLEAntisymm.le_antisymm
      le_total := IsLETotal.le_total
      decLE := fun _ _ => Classical.propDecidable _ }

/-- In an ordered field given by `≤`, a product of positive elements is
positive. `ltOfLE_mul_pos` is the proof. -/
instance OrderedFieldLE.toIsMulPos {F : Type u} [OrderedFieldLE F] :
    IsMulPos F :=
    ⟨fun _ _ a_pos b_pos => ltOfLE_mul_pos a_pos b_pos⟩

/-- An ordered field given by `≤` is an ordered field. No law is written
here: the order is the instance above, and the laws of a strictly ordered
ring are found from `IsAddLEAddLeft` and `IsMulPos`. -/
noncomputable instance OrderedFieldLE.toOrderedField {F : Type u} [OrderedFieldLE F] :
    OrderedField F :=
    { }

end Aim
