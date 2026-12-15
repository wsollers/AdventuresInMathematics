/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NumberSystems.NaturalNumbers.Theorems.Divisibility

/-!
# The Archimedean property and division with a remainder

Olmsted, *The Real Number System*, §403, pp. 50–51, read for a system whose
first number is `0`.

**Theorem II, the Fundamental Theorem of Euclid.** "If `a` and `b` are
natural numbers there exist unique numbers `n` and `r`, each of which is
either `0` or a natural number, such that `r < a` and `b = na + r`."

Note 1 gives the four words: `r` is the *remainder* when `b` is divided by
`a`, `n` is the *quotient*, `b` is the *dividend* and `a` is the *divisor*.
Here the quotient is written `q`.

| Here | Statement | Olmsted §403 |
|---|---|---|
| `exists_lt_mul` | if `0 < a` then `b < n * a` for some `n` | Theorem I, the Archimedean property |
| `IsQuotientRemainder b a q r` | `b = q * a + r` and `r < a` | Theorem II, (1) and (2) |
| `IsQuotient b a q` | `IsQuotientRemainder b a q r` for some `r` | Note 1 |
| `IsRemainder b a r` | `IsQuotientRemainder b a q r` for some `q` | Note 1 |
| `exists_isQuotientRemainder` | if `0 < a` then some `q` and `r` | Theorem II, existence |
| `IsQuotientRemainder.unique` | the `q` and the `r` are the only ones | Theorem II, uniqueness |
| `dvd_iff_isRemainder_zero` | `a ∣ b` exactly when the remainder is `0` | |
| `even_or_odd` | every number is even or odd | Note 2 |
| `not_even_iff_odd` | not even exactly when odd | Note 2 |

**Reading `IsQuotientRemainder b a q r`.** The dividend `b` is first, then
the divisor `a`, then the two results: "`b` divided by `a` is `q`,
remainder `r`". For example `17` divided by `5` is `3`, remainder `2`:
`17 = 3 * 5 + 2` and `2 < 5`.

**With `0`.** Olmsted's `a` and `b` are at least `1`, and he says twice
that `n` and `r` may be `0`. Here `0` is a number, so nothing has to be
said about `n` and `r`. The divisor must not be `0`: no `r` has `r < 0`.
So `exists_isQuotientRemainder` asks for `0 < a`, and the same for the
Archimedean property, where `n * 0` is never greater than `b`. The
dividend `b` may be `0`.

**Even and odd.** `Even` and `Odd` are defined in
`Aim/Algebra/Divisibility.lean`. Olmsted's Note 2 takes the divisor `2`:
the remainder is `0` or `1`, so every number is `2n` or `2n + 1`.

## Mathlib

Mathlib has two functions on its own `Nat`, the quotient `b / a` and the
remainder `b % a`, and states this theorem about them: `Nat.div_add_mod`
(`a * (b / a) + b % a = b`), `Nat.mod_lt` (`b % a < a` when `0 < a`) and
`Nat.div_mod_unique`. It has no predicate like `IsQuotientRemainder`.

Here `/` and `%` on the natural numbers are not defined. They would be
chosen from `exists_isQuotientRemainder`, whose proof is open, or computed
by the construction. Until that is decided the theorem is stated with the
predicate, and the names in this file that are not Mathlib's follow the
naming rule. `even_or_odd` and `not_even_iff_odd` are Mathlib's names
(`Nat.even_or_odd`, `Nat.not_even_iff_odd`) and statements.

Mathlib's Archimedean property is a class, `Archimedean`, for an ordered
structure with a multiple `n • a`; its theorem `exists_lt_nsmul` is the
statement here with `n • a` for `n * a`. This project has its own class,
`ArchimedeanProperty`, for an ordered field
(`Aim/Algebra/Archimedean.lean`). The theorem here is about the natural
numbers alone and is no instance of either.

Source: Olmsted, *The Real Number System*, §403, Theorems I and II and
Notes 1 and 2 (pp. 50–51).

The three definitions are written. The six statements are written and
their proofs are open. Olmsted's proof of existence takes the least `m`
with `m * a > b`; the tools are `exists_lt_mul` and
`exists_isLeast_of_nonempty` (`Theorems/WellOrdering.lean`).

Throughout, `N` is a system of natural numbers and `a`, `b`, `n`, `q` and
`r` are elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The Archimedean property (Theorem I)

/-- **The Archimedean property of the natural numbers.** For `a > 0` and
any `b`, some multiple `n * a` is greater than `b`. -/
theorem exists_lt_mul {N : Type u} [NaturalNumbers N] {a : N}
    (ha : 0 < a) (b : N) : ∃ n : N, b < n * a := by
  sorry

-- ## Quotient and remainder (Note 1)

/-- `q` is the quotient and `r` is the remainder when the dividend `b` is
divided by the divisor `a`: `b = q * a + r` and `r < a`. -/
def IsQuotientRemainder {N : Type u} [NaturalNumbers N] (b a q r : N) :
    Prop :=
  b = q * a + r ∧ r < a

/-- `q` is the quotient when `b` is divided by `a`. -/
def IsQuotient {N : Type u} [NaturalNumbers N] (b a q : N) : Prop :=
  ∃ r : N, IsQuotientRemainder b a q r

/-- `r` is the remainder when `b` is divided by `a`. -/
def IsRemainder {N : Type u} [NaturalNumbers N] (b a r : N) : Prop :=
  ∃ q : N, IsQuotientRemainder b a q r

-- ## The Fundamental Theorem of Euclid (Theorem II)

/-- **The Fundamental Theorem of Euclid, existence.** For a divisor
`a > 0` and any dividend `b` there are a quotient `q` and a remainder `r`:
`b = q * a + r` and `r < a`. -/
theorem exists_isQuotientRemainder {N : Type u} [NaturalNumbers N] {a : N}
    (ha : 0 < a) (b : N) : ∃ q r : N, IsQuotientRemainder b a q r := by
  sorry

/-- **The Fundamental Theorem of Euclid, uniqueness.** The quotient and
the remainder are the only ones. -/
theorem IsQuotientRemainder.unique {N : Type u} [NaturalNumbers N]
    {b a q₁ r₁ q₂ r₂ : N} (h₁ : IsQuotientRemainder b a q₁ r₁)
    (h₂ : IsQuotientRemainder b a q₂ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  sorry

/-- For `a > 0`: `a` divides `b` exactly when the remainder of `b` divided
by `a` is `0`. -/
theorem dvd_iff_isRemainder_zero {N : Type u} [NaturalNumbers N] {a : N}
    (ha : 0 < a) (b : N) : a ∣ b ↔ IsRemainder b a 0 := by
  sorry

-- ## Even and odd (Note 2)

/-- Every natural number is even or odd. -/
theorem even_or_odd {N : Type u} [NaturalNumbers N] (n : N) :
    Even n ∨ Odd n := by
  sorry

/-- A natural number is not even exactly when it is odd. So no number is
both. -/
theorem not_even_iff_odd {N : Type u} [NaturalNumbers N] {n : N} :
    ¬ Even n ↔ Odd n := by
  sorry

end NaturalNumbers
end Aim
