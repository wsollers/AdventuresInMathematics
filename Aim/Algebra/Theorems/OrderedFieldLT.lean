/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.OrderedFieldPresentations
import Aim.Algebra.Theorems.OrderedRing
import Aim.OrderTheory.Orders.LinearOrder

/-!
# An ordered field given by `<` is an ordered field

`OrderedFieldLT F` has `<` and no `≤`
(`Aim/Algebra/Structures/OrderedFieldPresentations.lean`). This file
defines `≤` as `LEOfLT`, states each law `OrderedField` asks of it, and
assembles the certificate.

| Law `OrderedField` asks for | Statement here | From |
|---|---|---|
| `a ≤ a` | `leOfLT_refl` | the definition |
| `a ≤ b → b ≤ c → a ≤ c` | `leOfLT_trans` | transitivity of `<` |
| `a ≤ b → b ≤ a → a = b` | `leOfLT_antisymm` | trichotomy |
| `a ≤ b ∨ b ≤ a` | `leOfLT_total` | trichotomy |
| `a < b ↔ a ≤ b ∧ ¬b ≤ a` | `lt_iff_leOfLT_not_leOfLT` | trichotomy |
| `a ≤ b → a + c ≤ b + c` | `leOfLT_add_right` | the law for `<` |
| `0 < a → 0 < b → 0 < a * b` | a law of `OrderedFieldLT` | |

Every statement is an exercise, and each asks only for the laws of `<` its
proof needs. `0 ≤ 1` and `0 < a → b < c → a * b < a * c` are not stated:
`Aim/Algebra/Theorems/OrderedRing.lean` derives them from positive products.

Deciding `a ≤ b` uses classical logic, so the order is `noncomputable`.
-/

namespace Aim

universe u

-- ## Reading the definition

/-- `a` is at most `b` in the order defined by `<` exactly when `a < b` or
`a = b`. -/
lemma leOfLT_iff {X : Type u} [LT X] {a b : X} :
    LEOfLT a b ↔ a < b ∨ a = b := by
    sorry

-- ## The laws of an order, for `LEOfLT`

/-- `LEOfLT` is reflexive.

  ∀ a : X,  a ≤ a -/
lemma leOfLT_refl {X : Type u} [LT X] (a : X) :
    LEOfLT a a := by
    sorry

/-- `LEOfLT` is transitive.

  ∀ a b c : X,  a ≤ b → b ≤ c → a ≤ c -/
proposition leOfLT_trans {X : Type u} [LT X] [IsLTTrans X] {a b c : X}
    (a_le_b : LEOfLT a b) (b_le_c : LEOfLT b c) :
    LEOfLT a c := by
    sorry

/-- `LEOfLT` is antisymmetric.

  ∀ a b : X,  a ≤ b → b ≤ a → a = b -/
proposition leOfLT_antisymm {X : Type u} [LT X] [IsLTTrichotomy X] {a b : X}
    (a_le_b : LEOfLT a b) (b_le_a : LEOfLT b a) :
    a = b := by
    sorry

/-- `LEOfLT` is total.

  ∀ a b : X,  a ≤ b ∨ b ≤ a -/
proposition leOfLT_total {X : Type u} [LT X] [IsLTTrichotomy X] (a b : X) :
    LEOfLT a b ∨ LEOfLT b a := by
    sorry

/-- `<` is the asymmetric part of `LEOfLT`.

  ∀ a b : X,  a < b ↔ a ≤ b ∧ ¬b ≤ a -/
proposition lt_iff_leOfLT_not_leOfLT {X : Type u} [LT X] [IsLTTrichotomy X] {a b : X} :
    a < b ↔ LEOfLT a b ∧ ¬LEOfLT b a := by
    sorry

-- ## The order and addition

/-- Adding the same element on the right preserves `LEOfLT`.

  ∀ a b c : X,  a ≤ b → a + c ≤ b + c -/
proposition leOfLT_add_right {X : Type u} [Add X] [LT X] [IsAddLTAddLeft X] {a b : X}
    (a_le_b : LEOfLT a b) (c : X) :
    LEOfLT (a + c) (b + c) := by
    sorry

-- ## The certificate

/-- The order of an ordered field given by `<`: `≤` is `LEOfLT`, and `<` is
the relation it was given. -/
noncomputable instance OrderedFieldLT.toLinearOrder {F : Type u} [OrderedFieldLT F] :
    LinearOrder F :=
    { le := LEOfLT
      lt := fun a b => a < b
      le_refl := leOfLT_refl
      le_trans := fun _ _ _ a_le_b b_le_c => leOfLT_trans a_le_b b_le_c
      lt_iff_le_not_le := fun _ _ => lt_iff_leOfLT_not_leOfLT
      le_antisymm := fun _ _ a_le_b b_le_a => leOfLT_antisymm a_le_b b_le_a
      le_total := leOfLT_total
      decLE := fun _ _ => Classical.propDecidable _ }

/-- In an ordered field given by `<`, adding an element preserves `≤`.
`leOfLT_add_right` is the proof. -/
instance OrderedFieldLT.toIsAddLEAddLeft {F : Type u} [OrderedFieldLT F] :
    IsAddLEAddLeft F :=
    ⟨fun _ _ a_le_b c => leOfLT_add_right a_le_b c⟩

/-- An ordered field given by `<` is an ordered field. No law is written
here: the order is the instance above, and the laws of a strictly ordered
ring are found from `IsAddLEAddLeft` and `IsMulPos`. -/
noncomputable instance OrderedFieldLT.toOrderedField {F : Type u} [OrderedFieldLT F] :
    OrderedField F :=
    { }

end Aim
