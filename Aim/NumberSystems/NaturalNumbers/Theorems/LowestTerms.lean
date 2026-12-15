/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NumberSystems.NaturalNumbers.Theorems.Divisibility

/-!
# Relatively prime numbers and lowest terms

Olmsted, *The Real Number System*, §402, p. 50, read for a system whose
first number is `0`.

"Two natural numbers are relatively prime if and only if the only natural
number that divides both of them is unity; that is, if and only if they
have no common divisor greater than 1. A fraction `a/b`, where the
numerator `a` and the denominator `b` are natural numbers, is in lowest
terms, if and only if `a` and `b` are relatively prime."

| Here | Statement | Olmsted §402 |
|---|---|---|
| `Coprime a b` | every `c` with `c ∣ a` and `c ∣ b` is `1` | Definition |
| `RelativelyPrime a b` | `Coprime a b` | Definition |
| `InLowestTerms a b` | `Coprime a b` | Definition |
| `coprime_comm` | `Coprime a b ↔ Coprime b a` | |
| `not_coprime_iff_dvd` | not coprime exactly when some prime divides both | Theorem I |
| `coprime_of_dvd` | if no prime divides both then coprime | Theorem I, one direction |
| `exists_coprime_mul_eq_mul` | every fraction equals one in lowest terms | Theorem II |

**The name.** Mathlib's word is `Coprime`, and that is the definition
here. `RelativelyPrime` is Olmsted's word and is an `abbrev` for it.

**A fraction.** The natural numbers have no division, so there is no
fraction `a/b` to speak of yet. `InLowestTerms a b` is a statement about
the two numbers: the numerator `a` and the denominator `b` are relatively
prime. Two fractions `a/b` and `c/d` are equal exactly when
`a * d = c * b`, and that equation is how Theorem II says "equal" without
dividing. When the rational numbers are built, `a/b = c/d` will be this
equation.

**Theorem I as two statements.** Olmsted: "Two natural numbers are
relatively prime if and only if they have no common prime divisor."
Mathlib states the same fact with both sides negated,
`Nat.Prime.not_coprime_iff_dvd`, and gives one direction its own name,
`Nat.coprime_of_dvd`. Both are here, with Mathlib's statements. The first
is named `not_coprime_iff_dvd`, without Mathlib's `Prime.` in front: that
prefix lets Mathlib's name be written after a dot, and nothing in the
statement is a hypothesis of the form `Prime p`.

**Mathlib's definition is different.** `Nat.Coprime m n` there means
`Nat.gcd m n = 1`. That the two agree is Olmsted's Theorem II of §408,
`coprime_iff_isGCD_one` in `Theorems/GCD.lean`.

**With `0`.** `Coprime 0 b` holds exactly when `b = 1`, because every
number divides `0`. `0` and `0` are not relatively prime.

**Theorem II.** Olmsted's fraction has a denominator that is a natural
number, so not `0`. Here the hypothesis `0 < b` says so, and the
conclusion gives a denominator `d` with `0 < d`.

Not here: that the fraction in lowest terms is unique. Olmsted proves it
later (§404, Theorem V) with machinery this file does not have.

Source: Olmsted, *The Real Number System*, §402 (p. 50).

The three definitions are written. The four statements are written and
their proofs are open.

Throughout, `N` is a system of natural numbers and `a`, `b`, `c`, `d`, `m`,
`n` and `p` are elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## Relatively prime (Definition)

/-- `a` and `b` are relatively prime: the only number that divides both
is `1`. -/
def Coprime {N : Type u} [NaturalNumbers N] (a b : N) : Prop :=
  ∀ c : N, c ∣ a → c ∣ b → c = 1

/-- Readable name for `Coprime`. -/
abbrev RelativelyPrime {N : Type u} [NaturalNumbers N] (a b : N) : Prop :=
  Coprime a b

/-- The fraction with numerator `a` and denominator `b` is in lowest
terms: `a` and `b` are relatively prime. -/
abbrev InLowestTerms {N : Type u} [NaturalNumbers N] (a b : N) : Prop :=
  Coprime a b

/-- `a` and `b` are relatively prime exactly when `b` and `a` are. -/
theorem coprime_comm {N : Type u} [NaturalNumbers N] {a b : N} :
    Coprime a b ↔ Coprime b a := by
  sorry

-- ## No common prime divisor (Theorem I)

/-- Two numbers are not relatively prime exactly when some prime divides
both. -/
theorem not_coprime_iff_dvd {N : Type u} [NaturalNumbers N] {m n : N} :
    ¬ Coprime m n ↔ ∃ p : N, Prime p ∧ p ∣ m ∧ p ∣ n := by
  sorry

/-- Two numbers with no common prime divisor are relatively prime. -/
theorem coprime_of_dvd {N : Type u} [NaturalNumbers N] {m n : N}
    (h : ∀ k : N, Prime k → k ∣ m → ¬ k ∣ n) : Coprime m n := by
  sorry

-- ## Reduction to lowest terms (Theorem II)

/-- Every fraction is equal to a fraction in lowest terms: for `a` and
`b` with `0 < b` there are relatively prime `c` and `d`, with `0 < d`, such
that `a * d = c * b`. -/
theorem exists_coprime_mul_eq_mul {N : Type u} [NaturalNumbers N] (a b : N)
    (hb : 0 < b) :
    ∃ c d : N, 0 < d ∧ Coprime c d ∧ a * d = c * b := by
  sorry

end NaturalNumbers
end Aim
