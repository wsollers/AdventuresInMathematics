/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Divisibility
import Aim.Algebra.Structures.Semiring

/-!
# The laws of `∣`

`a ∣ b` means `b = a * c` for some `c` (`Aim/Algebra/Divisibility.lean`).
This file states what follows from that definition and the laws of `*` and
`+`. Each statement assumes the lowest structure of
`Aim/Algebra/Structures/` that has the laws its proof uses, so each holds
for the natural numbers, which are a commutative semiring, and for a field.

| Here | Statement | Assumes | Olmsted §401 |
|---|---|---|---|
| `dvd_refl` | `a ∣ a` | `Monoid` | Examples: "`n ∣ n`, since `n = n · 1`" |
| `one_dvd` | `1 ∣ a` | `Monoid` | Examples: "`1 ∣ n`, since `n = 1 · n`" |
| `dvd_trans` | if `a ∣ b` and `b ∣ c` then `a ∣ c` | `Semigroup` | Theorem I, first sentence |
| `dvd_mul_right` | `a ∣ a * b` | `Semigroup` | |
| `dvd_mul_left` | `a ∣ b * a` | `CommMonoid` | |
| `dvd_mul_of_dvd_left` | if `a ∣ b` then `a ∣ b * c` | `Semigroup` | Theorem I, second sentence |
| `dvd_mul_of_dvd_right` | if `a ∣ b` then `a ∣ c * b` | `CommMonoid` | |
| `dvd_add` | if `a ∣ b` and `a ∣ c` then `a ∣ b + c` | `CommSemiring` | Theorem I, third sentence |
| `dvd_zero` | `a ∣ 0` | `CommSemiring` | |
| `zero_dvd_iff` | `0 ∣ a ↔ a = 0` | `CommSemiring` | |
| `even_iff_exists_two_mul` | `Even a ↔ ∃ b, a = 2 * b` | `CommSemiring` | §403, Note 2 |
| `even_iff_two_dvd` | `Even a ↔ 2 ∣ a` | `CommSemiring` | |
| `even_two_mul` | `Even (2 * a)` | `CommSemiring` | |
| `odd_two_mul_add_one` | `Odd (2 * a + 1)` | `CommSemiring` | |

Every name is Mathlib's, and so is every statement. Mathlib assumes less in
four places, with structures this project has not written:
`dvd_mul_left` and `dvd_mul_of_dvd_right` assume a commutative semigroup
there, `dvd_add` a semigroup with a left distributive law, and `dvd_zero`
and `zero_dvd_iff` a semigroup with a zero.

Olmsted's numbers start at `1`, so `0` is in none of his statements. With
`0` among the numbers, `dvd_zero` says that every number divides `0`, and
`zero_dvd_iff` that `0` divides only `0`.

The rest of Olmsted's Theorem I uses the order or the primes and is stated
for the natural numbers, in
`Aim/NumberSystems/NaturalNumbers/Theorems/Divisibility.lean`.

Source: Olmsted, *The Real Number System*, §401, Theorem I (p. 48).

The fourteen statements are written. Their proofs are open. Each starts
from `dvd_def`.

Throughout, `X` is a type with the structure named in each statement and
`a`, `b` and `c` are elements of `X`.
-/

namespace Aim

universe u

-- ## Every element divides itself; one divides every element

/-- `a ∣ a`. -/
theorem dvd_refl {X : Type u} [Monoid X] (a : X) :
    a ∣ a := by
  sorry

/-- `1 ∣ a`. -/
theorem one_dvd {X : Type u} [Monoid X] (a : X) :
    1 ∣ a := by
  sorry

-- ## Transitivity

/-- If `a ∣ b` and `b ∣ c` then `a ∣ c`. -/
theorem dvd_trans {X : Type u} [Semigroup X] {a b c : X}
    (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  sorry

-- ## Products

/-- `a ∣ a * b`. -/
theorem dvd_mul_right {X : Type u} [Semigroup X] (a b : X) :
    a ∣ a * b := by
  sorry

/-- `a ∣ b * a`. -/
theorem dvd_mul_left {X : Type u} [CommMonoid X] (a b : X) :
    a ∣ b * a := by
  sorry

/-- If `a ∣ b` then `a ∣ b * c`. -/
theorem dvd_mul_of_dvd_left {X : Type u} [Semigroup X] {a b : X}
    (h : a ∣ b) (c : X) : a ∣ b * c := by
  sorry

/-- If `a ∣ b` then `a ∣ c * b`. -/
theorem dvd_mul_of_dvd_right {X : Type u} [CommMonoid X] {a b : X}
    (h : a ∣ b) (c : X) : a ∣ c * b := by
  sorry

-- ## Sums

/-- If `a ∣ b` and `a ∣ c` then `a ∣ b + c`. -/
theorem dvd_add {X : Type u} [CommSemiring X] {a b c : X}
    (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c := by
  sorry

-- ## Zero

/-- `a ∣ 0`: every element divides zero. -/
theorem dvd_zero {X : Type u} [CommSemiring X] (a : X) :
    a ∣ 0 := by
  sorry

/-- `0 ∣ a` exactly when `a = 0`: zero divides only zero. -/
theorem zero_dvd_iff {X : Type u} [CommSemiring X] {a : X} :
    0 ∣ a ↔ a = 0 := by
  sorry

-- ## Even and odd

/-- `a` is even exactly when `a = 2 * b` for some `b`. This is Olmsted's
form of the definition. -/
theorem even_iff_exists_two_mul {X : Type u} [CommSemiring X] {a : X} :
    Even a ↔ ∃ b : X, a = 2 * b := by
  sorry

/-- `a` is even exactly when `2 ∣ a`. -/
theorem even_iff_two_dvd {X : Type u} [CommSemiring X] {a : X} :
    Even a ↔ 2 ∣ a := by
  sorry

/-- `2 * a` is even. -/
theorem even_two_mul {X : Type u} [CommSemiring X] (a : X) :
    Even (2 * a) := by
  sorry

/-- `2 * a + 1` is odd. -/
theorem odd_two_mul_add_one {X : Type u} [CommSemiring X] (a : X) :
    Odd (2 * a + 1) := by
  sorry

end Aim
