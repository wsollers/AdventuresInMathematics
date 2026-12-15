/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NumberSystems.NaturalNumbers.Theorems.LowestTerms

/-!
# The greatest common divisor and the least common multiple

Olmsted, *The Real Number System*, §408, pp. 56–58, read for a system whose
first number is `0`. The section is starred in the book.

**Definition I.** `d` is the greatest common divisor (GCD) of `a` and `b`
when (i) `d ∣ a` and `d ∣ b`, and (ii) whenever `c ∣ a` and `c ∣ b`, then
`c ∣ d`. Olmsted writes `d = (a, b)`.

**Definition II.** `e` is the least common multiple (LCM) of `a` and `b`
when (i) `a ∣ e` and `b ∣ e`, and (ii) whenever `a ∣ c` and `b ∣ c`, then
`e ∣ c`. Olmsted writes `e = [a, b]`.

| Here | Statement | Olmsted §408 |
|---|---|---|
| `IsGCD a b d` | `d ∣ a`, `d ∣ b`, and every common divisor divides `d` | Definition I |
| `IsLCM a b e` | `a ∣ e`, `b ∣ e`, and `e` divides every common multiple | Definition II |
| `exists_isGCD` | every `a` and `b` have a GCD | Theorem I, existence |
| `IsGCD.unique` | they have only one | Theorem I, uniqueness |
| `coprime_iff_isGCD_one` | relatively prime exactly when the GCD is `1` | Theorem II |
| `coprime_of_isGCD` | `a = a₁ * d` and `b = b₁ * d` give `a₁`, `b₁` relatively prime | Theorem III |
| `exists_isLCM` | every `a` and `b` have an LCM | Theorem IV, existence |
| `IsLCM.unique` | they have only one | Theorem IV, uniqueness |
| `mul_eq_mul_of_isGCD_of_isLCM` | `d * e = a * b` | Theorem IV, (3): `(a, b)[a, b] = ab` |

**"Greatest" and "least" are by `∣`, not by `≤`.** Condition (ii) says
that every common divisor *divides* `d`. For numbers that are not `0` this
makes `d` the largest common divisor as well (`le_of_dvd`), which is how
Olmsted introduces it before the definition.

**With `0`.** Every number divides `0`, so the common divisors of `0` and
`0` are all the numbers, and there is no largest one. By the definition
with `∣` their GCD is `0`: it is the one number that every number divides.
So `exists_isGCD` needs no hypothesis. In the same way the LCM of `0` and
`b` is `0`. Theorem III asks for `0 < d`, which rules out `a = b = 0`:
there `d = 0` and `a₁`, `b₁` could be anything.

## Mathlib

Mathlib has two functions on its own `Nat`, `Nat.gcd` and `Nat.lcm`, and
no predicate. The two parts of each definition here are its theorems
`Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, `Nat.dvd_gcd`, and
`Nat.dvd_lcm_left`, `Nat.dvd_lcm_right`, `Nat.lcm_dvd`; the two definitions
are the right-hand sides of `Nat.gcd_eq_iff` and `Nat.lcm_eq_iff`.
Theorem IV, (3), is `Nat.gcd_mul_lcm`.

Here `gcd` and `lcm` are not functions yet. A function would be chosen
from `exists_isGCD`, whose proof is open, or computed by the Euclidean
algorithm (Olmsted, §407), which is not written. So the names in this file
are the project's own and follow the naming rule.

Not here: the Euclidean algorithm (§407); Theorem V of §408, which writes
the GCD as `ma - nb` and needs a subtraction; divisibility of products
(§404), which Olmsted's proof of Theorem IV cites.

Source: Olmsted, *The Real Number System*, §408 (pp. 56–58).

The two definitions are written. The seven statements are written and
their proofs are open.

Throughout, `N` is a system of natural numbers and `a`, `b`, `c`, `d` and
`e` are elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The two definitions

/-- `d` is the greatest common divisor of `a` and `b`: `d` divides both,
and every number that divides both divides `d`. -/
def IsGCD {N : Type u} [NaturalNumbers N] (a b d : N) : Prop :=
  (d ∣ a ∧ d ∣ b) ∧ ∀ c : N, c ∣ a → c ∣ b → c ∣ d

/-- `e` is the least common multiple of `a` and `b`: both divide `e`, and
`e` divides every number that both divide. -/
def IsLCM {N : Type u} [NaturalNumbers N] (a b e : N) : Prop :=
  (a ∣ e ∧ b ∣ e) ∧ ∀ c : N, a ∣ c → b ∣ c → e ∣ c

-- ## The greatest common divisor (Theorems I to III)

/-- Any two natural numbers have a greatest common divisor. -/
theorem exists_isGCD {N : Type u} [NaturalNumbers N] (a b : N) :
    ∃ d : N, IsGCD a b d := by
  sorry

/-- Two numbers have only one greatest common divisor. -/
theorem IsGCD.unique {N : Type u} [NaturalNumbers N] {a b d₁ d₂ : N}
    (h₁ : IsGCD a b d₁) (h₂ : IsGCD a b d₂) : d₁ = d₂ := by
  sorry

/-- Two numbers are relatively prime exactly when their greatest common
divisor is `1`. -/
theorem coprime_iff_isGCD_one {N : Type u} [NaturalNumbers N] {a b : N} :
    Coprime a b ↔ IsGCD a b 1 := by
  sorry

/-- Dividing two numbers by their greatest common divisor leaves
relatively prime numbers: if `d > 0` is the GCD of `a` and `b`, with
`a = a₁ * d` and `b = b₁ * d`, then `a₁` and `b₁` are relatively prime. -/
theorem coprime_of_isGCD {N : Type u} [NaturalNumbers N] {a b d a₁ b₁ : N}
    (h : IsGCD a b d) (hd : 0 < d) (ha : a = a₁ * d) (hb : b = b₁ * d) :
    Coprime a₁ b₁ := by
  sorry

-- ## The least common multiple (Theorem IV)

/-- Any two natural numbers have a least common multiple. -/
theorem exists_isLCM {N : Type u} [NaturalNumbers N] (a b : N) :
    ∃ e : N, IsLCM a b e := by
  sorry

/-- Two numbers have only one least common multiple. -/
theorem IsLCM.unique {N : Type u} [NaturalNumbers N] {a b e₁ e₂ : N}
    (h₁ : IsLCM a b e₁) (h₂ : IsLCM a b e₂) : e₁ = e₂ := by
  sorry

/-- The greatest common divisor times the least common multiple is the
product of the two numbers. -/
theorem mul_eq_mul_of_isGCD_of_isLCM {N : Type u} [NaturalNumbers N]
    {a b d e : N} (hd : IsGCD a b d) (he : IsLCM a b e) :
    d * e = a * b := by
  sorry

end NaturalNumbers
end Aim
