/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.OrderedField.Multiplication.Signs

/-!
# Inverses and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

/-- A positive element has a positive inverse. -/
lemma inv_pos_of_pos {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : 0 < a⁻¹ := by
  sorry

/-- A negative element has a negative inverse. -/
lemma inv_neg_of_neg {F : Type u} [OrderedField F] {a : F}
    (ha : a < 0) : a⁻¹ < 0 := by
  sorry

-- ## The inverse reverses order

/-- Between positive elements, taking inverses reverses `≤`.

  ∀ a b : F,  0 < a → 0 < b → (a⁻¹ ≤ b⁻¹ ↔ b ≤ a) -/
lemma inv_le_inv₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a⁻¹ ≤ b⁻¹ ↔ b ≤ a := by
  sorry

/-- Between positive elements, taking inverses reverses `<`.

  ∀ a b : F,  0 < a → 0 < b → (a⁻¹ < b⁻¹ ↔ b < a) -/
lemma inv_lt_inv₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a⁻¹ < b⁻¹ ↔ b < a := by
  sorry

/-- Above a positive element, the larger element has the smaller inverse.

  ∀ a b : F,  0 < b → b ≤ a → a⁻¹ ≤ b⁻¹ -/
lemma inv_anti₀ {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) (hba : b ≤ a) : a⁻¹ ≤ b⁻¹ := by
  sorry

/-- Above a positive element, the strictly larger element has the strictly smaller inverse.

  ∀ a b : F,  0 < b → b < a → a⁻¹ < b⁻¹ -/
lemma inv_strictAnti₀ {F : Type u} [OrderedField F] {a b : F}
    (hb : 0 < b) (hba : b < a) : a⁻¹ < b⁻¹ := by
  sorry

/-- Between negative elements, taking inverses reverses `≤`.

  ∀ a b : F,  a < 0 → b < 0 → (a⁻¹ ≤ b⁻¹ ↔ b ≤ a) -/
lemma inv_le_inv_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : b < 0) : a⁻¹ ≤ b⁻¹ ↔ b ≤ a := by
  sorry

/-- Between negative elements, taking inverses reverses `<`.

  ∀ a b : F,  a < 0 → b < 0 → (a⁻¹ < b⁻¹ ↔ b < a) -/
lemma inv_lt_inv_of_neg {F : Type u} [OrderedField F] {a b : F}
    (ha : a < 0) (hb : b < 0) : a⁻¹ < b⁻¹ ↔ b < a := by
  sorry

-- ## An inverse compared with one

/-- The inverse of a positive element is at most one exactly when the element is at least one.

  ∀ a : F,  0 < a → (a⁻¹ ≤ 1 ↔ 1 ≤ a) -/
lemma inv_le_one₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : a⁻¹ ≤ 1 ↔ 1 ≤ a := by
  sorry

/-- The inverse of a positive element is below one exactly when the element is above one.

  ∀ a : F,  0 < a → (a⁻¹ < 1 ↔ 1 < a) -/
lemma inv_lt_one₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : a⁻¹ < 1 ↔ 1 < a := by
  sorry

/-- The inverse of a positive element is at least one exactly when the element is at most one.

  ∀ a : F,  0 < a → (1 ≤ a⁻¹ ↔ a ≤ 1) -/
lemma one_le_inv₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : 1 ≤ a⁻¹ ↔ a ≤ 1 := by
  sorry

/-- The inverse of a positive element is above one exactly when the element is below one.

  ∀ a : F,  0 < a → (1 < a⁻¹ ↔ a < 1) -/
lemma one_lt_inv₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 0 < a) : 1 < a⁻¹ ↔ a < 1 := by
  sorry

/-- The inverse of an element at least one is at most one.

  ∀ a : F,  1 ≤ a → a⁻¹ ≤ 1 -/
lemma inv_le_one_of_one_le₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 1 ≤ a) : a⁻¹ ≤ 1 := by
  sorry

/-- The inverse of an element above one is below one.

  ∀ a : F,  1 < a → a⁻¹ < 1 -/
lemma inv_lt_one_of_one_lt₀ {F : Type u} [OrderedField F] {a : F}
    (ha : 1 < a) : a⁻¹ < 1 := by
  sorry

-- ## Exchanging an inverse across `≤` and `<`

/-- Between positive elements, the inverse on the left of `≤` exchanges with the right side.

  ∀ a b : F,  0 < a → 0 < b → (a⁻¹ ≤ b ↔ b⁻¹ ≤ a) -/
lemma inv_le_comm₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a⁻¹ ≤ b ↔ b⁻¹ ≤ a := by
  sorry

/-- Between positive elements, the inverse on the right of `≤` exchanges with the left side.

  ∀ a b : F,  0 < a → 0 < b → (a ≤ b⁻¹ ↔ b ≤ a⁻¹) -/
lemma le_inv_comm₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a ≤ b⁻¹ ↔ b ≤ a⁻¹ := by
  sorry

/-- Between positive elements, the inverse on the left of `<` exchanges with the right side.

  ∀ a b : F,  0 < a → 0 < b → (a⁻¹ < b ↔ b⁻¹ < a) -/
lemma inv_lt_comm₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a⁻¹ < b ↔ b⁻¹ < a := by
  sorry

/-- Between positive elements, the inverse on the right of `<` exchanges with the left side.

  ∀ a b : F,  0 < a → 0 < b → (a < b⁻¹ ↔ b < a⁻¹) -/
lemma lt_inv_comm₀ {F : Type u} [OrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : a < b⁻¹ ↔ b < a⁻¹ := by
  sorry

-- ## Moving a positive inverse factor across `≤` and `<`

/-- A positive inverse factor in front, on the left of `≤`, moves across as a factor in front.

  ∀ a b c : F,  0 < c → (c⁻¹ * b ≤ a ↔ b ≤ c * a) -/
lemma inv_mul_le_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : c⁻¹ * b ≤ a ↔ b ≤ c * a := by
  sorry

/-- A positive inverse factor in front, on the right of `≤`, moves across as a factor in front.

  ∀ a b c : F,  0 < c → (a ≤ c⁻¹ * b ↔ c * a ≤ b) -/
lemma le_inv_mul_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a ≤ c⁻¹ * b ↔ c * a ≤ b := by
  sorry

/-- A positive inverse factor behind, on the left of `≤`, moves across as a factor behind.

  ∀ a b c : F,  0 < c → (b * c⁻¹ ≤ a ↔ b ≤ a * c) -/
lemma mul_inv_le_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : b * c⁻¹ ≤ a ↔ b ≤ a * c := by
  sorry

/-- A positive inverse factor behind, on the right of `≤`, moves across as a factor behind.

  ∀ a b c : F,  0 < c → (a ≤ b * c⁻¹ ↔ a * c ≤ b) -/
lemma le_mul_inv_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a ≤ b * c⁻¹ ↔ a * c ≤ b := by
  sorry

/-- A positive inverse factor in front, on the left of `<`, moves across as a factor in front.

  ∀ a b c : F,  0 < c → (c⁻¹ * b < a ↔ b < c * a) -/
lemma inv_mul_lt_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : c⁻¹ * b < a ↔ b < c * a := by
  sorry

/-- A positive inverse factor in front, on the right of `<`, moves across as a factor in front.

  ∀ a b c : F,  0 < c → (a < c⁻¹ * b ↔ c * a < b) -/
lemma lt_inv_mul_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a < c⁻¹ * b ↔ c * a < b := by
  sorry

/-- A positive inverse factor behind, on the left of `<`, moves across as a factor behind.

  ∀ a b c : F,  0 < c → (b * c⁻¹ < a ↔ b < a * c) -/
lemma mul_inv_lt_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : b * c⁻¹ < a ↔ b < a * c := by
  sorry

/-- A positive inverse factor behind, on the right of `<`, moves across as a factor behind.

  ∀ a b c : F,  0 < c → (a < b * c⁻¹ ↔ a * c < b) -/
lemma lt_mul_inv_iff₀ {F : Type u} [OrderedField F] {a b c : F}
    (hc : 0 < c) : a < b * c⁻¹ ↔ a * c < b := by
  sorry

end Aim
