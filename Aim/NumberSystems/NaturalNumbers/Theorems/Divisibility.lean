/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.Divisibility
import Aim.Sequences.PartialSums
import Aim.NumberSystems.NaturalNumbers.Theorems.Multiplication
import Aim.NumberSystems.NaturalNumbers.Theorems.WellOrdering

/-!
# Divisors and multiples; composite and prime numbers

Olmsted, *The Real Number System*, §401, pp. 48–49, read for a system whose
first number is `0`.

`m ∣ k` means `k = m * n` for some `n`. The definition and the laws that
need only `*` and `+` are in `Aim/Algebra/Divisibility.lean` and
`Aim/Algebra/Theorems/Divisibility.lean`; they hold here because the
natural numbers are a commutative semiring. This file has what needs the
order: the composite and the prime numbers, and Olmsted's five theorems.

| Here | Statement | Olmsted §401 |
|---|---|---|
| `Composite k` | `k = m * n` for some `m > 1` and `n > 1` | Definition I |
| `Prime p` | `p > 1` and `p` is not composite | Definition I |
| `dvd_add_right` | if `a ∣ b` then `a ∣ b + c ↔ a ∣ c` | Theorem I: if `k ∣ m`, `k ∣ n` and `m < n` then `k ∣ (n - m)` |
| `le_of_dvd` | if `0 < n` and `m ∣ n` then `m ≤ n` | Theorem I: if `k ∣ m` then `k ≤ m` |
| `dvd_antisymm` | if `m ∣ n` and `n ∣ m` then `m = n` | Theorem I: if `k ∣ m` and `m ∣ k` then `k = m` |
| `dvd_one` | `n ∣ 1 ↔ n = 1` | used in the proof of Theorem IV |
| `prime_def` | `Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p` | |
| `Prime.one_lt` | if `Prime p` then `1 < p` | Definition I |
| `not_prime_one` | `1` is not prime | Definition I |
| `prime_two` | `2` is prime | Examples |
| `prime_dvd_prime_iff_eq` | for primes `p` and `q`, `p ∣ q ↔ p = q` | Theorem I, last sentence |
| `exists_isLeast_one_lt_dvd` | if `1 < n` then `n` has a least divisor greater than `1` | Theorem II, first sentence |
| `prime_of_isLeast_one_lt_dvd` | that least divisor is prime | Theorem II, second sentence |
| `exists_prime_and_dvd` | if `1 < n` then `n` has a prime divisor | Theorem III |
| `exists_infinite_primes` | for every `n` there is a prime `p` with `n ≤ p` | Theorem IV |
| `exists_eq_partialProd_primes` | if `1 < n` then `n` is a product of primes | Theorem V |

The first three parts of Olmsted's Theorem I are `dvd_trans`,
`dvd_mul_of_dvd_left` and `dvd_add` in
`Aim/Algebra/Theorems/Divisibility.lean`.

## What changes with `0` among the numbers

Olmsted's numbers start at `1`. Here `0` is a number, and:

* Every number divides `0` (`dvd_zero`), so `0` is a multiple of
  everything. `0` divides only `0` (`zero_dvd_iff`).
* "If `k ∣ m` then `k ≤ m`" is false for `m = 0`: `5 ∣ 0`. So `le_of_dvd`
  asks for `0 < n`.
* `0` and `1` are neither composite nor prime: `Composite` asks for two
  factors greater than `1`, whose product is at least `4`, and `Prime` asks
  for `1 < p`.
* Olmsted's "if `k ∣ m`, `k ∣ n` and `m < n` then `k ∣ (n - m)`" uses a
  subtraction, which the natural numbers do not have. With `n` written as
  `m + c`, the difference is `c`, and the statement is one direction of
  `dvd_add_right`.

## Mathlib

`Nat.Prime` there is defined another way (`p` is not `1`, and whenever
`p = a * b` one of `a` and `b` is `1`); `prime_def` is
Mathlib's theorem connecting it to divisors, with Mathlib's statement. The
definition here is Olmsted's. Mathlib has no `Composite`: it writes
`¬ Nat.Prime n`.

Mathlib has a function for the least divisor, `Nat.minFac`, with
`Nat.minFac_dvd`, `Nat.minFac_prime` and `Nat.minFac_le_of_dvd`. Here the
least divisor is not a function yet: a function would be chosen from
`exists_isLeast_one_lt_dvd`, whose proof is open. So Theorem II is stated
with `IsLeast` and the set of divisors greater than `1`, and its two names
follow the naming rule.

`exists_prime_and_dvd` has Mathlib's name with Olmsted's hypothesis `1 < n`.
Mathlib's hypothesis is `n ≠ 1`, which also covers `n = 0`.

Mathlib states Theorem V with the list of prime factors,
`Nat.prod_primeFactorsList`. Here the primes are the first `m` terms of a
sequence and their product is `p.partialProd m`
(`Aim/Sequences/PartialSums.lean`), which is Olmsted's
`n = p_1 p_2 ⋯ p_m`.

"There are infinitely many primes" is stated as Mathlib's
`Nat.exists_infinite_primes`: beyond every number there is a prime. That
the set of primes is infinite in the sense of `Set.Infinite` is not stated.

The two definitions are written. The fourteen statements are written and
their proofs are open. Olmsted's proofs of Theorems II and V take the least
or the greatest member of a set; the tool is
`exists_isLeast_of_nonempty` in `Theorems/WellOrdering.lean`.

Throughout, `N` is a system of natural numbers and `a`, `b`, `c`, `k`, `m`,
`n`, `p` and `q` are elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## Composite and prime (Definition I)

/-- `k` is composite: `k = m * n` for some `m > 1` and `n > 1`. -/
def Composite {N : Type u} [NaturalNumbers N] (k : N) : Prop :=
  ∃ m n : N, 1 < m ∧ 1 < n ∧ k = m * n

/-- `p` is prime: `p > 1` and `p` is not composite. -/
def Prime {N : Type u} [NaturalNumbers N] (p : N) : Prop :=
  1 < p ∧ ¬ Composite p

-- ## Divisibility and the order (Theorem I)

/-- If `a ∣ b`, then `a` divides `b + c` exactly when it divides `c`. -/
theorem dvd_add_right {N : Type u} [NaturalNumbers N] {a b c : N}
    (h : a ∣ b) : a ∣ b + c ↔ a ∣ c := by
  sorry

/-- A divisor of a positive number is at most that number. -/
theorem le_of_dvd {N : Type u} [NaturalNumbers N] {m n : N}
    (h1 : 0 < n) (h2 : m ∣ n) : m ≤ n := by
  sorry

/-- Two numbers that divide each other are equal. -/
theorem dvd_antisymm {N : Type u} [NaturalNumbers N] {m n : N}
    (h1 : m ∣ n) (h2 : n ∣ m) : m = n := by
  sorry

/-- Only `1` divides `1`. -/
theorem dvd_one {N : Type u} [NaturalNumbers N] {n : N} :
    n ∣ 1 ↔ n = 1 := by
  sorry

-- ## Primes

/-- `p` is prime exactly when `2 ≤ p` and the only divisors of `p` are `1`
and `p`. -/
theorem prime_def {N : Type u} [NaturalNumbers N] {p : N} :
    Prime p ↔ 2 ≤ p ∧ ∀ m : N, m ∣ p → m = 1 ∨ m = p := by
  sorry

/-- A prime is greater than `1`. -/
theorem Prime.one_lt {N : Type u} [NaturalNumbers N] {p : N}
    (h : Prime p) : 1 < p := by
  sorry

/-- `1` is not prime. -/
theorem not_prime_one {N : Type u} [NaturalNumbers N] :
    ¬ Prime (1 : N) := by
  sorry

/-- `2` is prime. -/
theorem prime_two {N : Type u} [NaturalNumbers N] :
    Prime (2 : N) := by
  sorry

/-- A prime divides a prime only when they are equal. -/
theorem prime_dvd_prime_iff_eq {N : Type u} [NaturalNumbers N] {p q : N}
    (pp : Prime p) (qp : Prime q) : p ∣ q ↔ p = q := by
  sorry

-- ## The least divisor greater than `1` (Theorem II)

/-- Every natural number greater than `1` has a least divisor greater
than `1`. -/
theorem exists_isLeast_one_lt_dvd {N : Type u} [SetModel N] [NaturalNumbers N] {n : N}
    (h : 1 < n) : ∃ p : N, IsLeast {m : N | 1 < m ∧ m ∣ n} p := by
  sorry

/-- The least divisor greater than `1` is prime. -/
theorem prime_of_isLeast_one_lt_dvd {N : Type u} [SetModel N] [NaturalNumbers N] {n p : N}
    (h : IsLeast {m : N | 1 < m ∧ m ∣ n} p) : Prime p := by
  sorry

-- ## A prime divisor (Theorem III)

/-- Every natural number greater than `1` has a prime divisor. -/
theorem exists_prime_and_dvd {N : Type u} [NaturalNumbers N] {n : N}
    (h : 1 < n) : ∃ p : N, Prime p ∧ p ∣ n := by
  sorry

-- ## Infinitely many primes (Theorem IV)

/-- There are infinitely many primes: for every `n` there is a prime `p`
with `n ≤ p`. -/
theorem exists_infinite_primes {N : Type u} [NaturalNumbers N] (n : N) :
    ∃ p : N, n ≤ p ∧ Prime p := by
  sorry

-- ## A product of primes (Theorem V)

/-- Every natural number greater than `1` is a product of finitely many
primes: there are a sequence `p` and a number of terms `m ≥ 1` such that
the first `m` terms of `p` are prime and their product is `n`. -/
theorem exists_eq_partialProd_primes {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {n : N}
    (h : 1 < n) :
    ∃ (p : Sequence N (Set.univ : Set N)) (m : N),
      0 < m ∧ (∀ k : N, k < m → Prime (p k)) ∧ n = p.partialProd m := by
  sorry

end NaturalNumbers
end Aim
