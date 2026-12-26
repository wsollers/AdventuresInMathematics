/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Sequences.PartialSums

/-!
# Arithmetic and geometric sequences of natural numbers

Olmsted, §314. A sequence is *arithmetic* when each term is the one before
it plus a fixed number `d`, the *common difference*. It is *geometric* when
each term is the one before it times a fixed number `r`, the *common
ratio*. Olmsted defines both by a formula for the term with index `n`, and
this file does the same.

| Here | Statement | Olmsted §314 |
|---|---|---|
| `Sequence.IsArithmetic a` | `a n = c + n * d` for some `c` and `d` and every `n` | Definition I: `a_n = a + (n - 1)d` |
| `Sequence.IsGeometric a` | `a n = c * r ^ n` for some `c` and `r` and every `n` | Definition II: `a_n = a r^(n - 1)` |
| `isArithmetic_iff_succ` | arithmetic exactly when `a (succ n) = a n + d` for some `d` | "`a_n - a_(n-1) = d`" |
| `isGeometric_iff_succ` | geometric exactly when `a (succ n) = a n * r` for some `r` | "`a_n / a_(n-1) = r`" |
| `partialSum_arithmetic` | `2 * S = 2 * (succ n * c) + n * succ n * d` | Theorem I, `S_n = na + ½(n - 1)nd` |
| `partialSum_arithmetic_first_last` | `2 * S = succ n * (a 0 + a n)` | Theorem I, `S_n = ½n(a_1 + a_n)` |
| `partialSum_geometric` | `S * r + c = S + c * r ^ n` | Theorem II, `S_n = a(1 - r^n)/(1 - r)` |
| `partialSum_geometric_of_ratio_one` | `S = n * c` when `r = 1` | Theorem II, `S_n = na` |

In the two rows for Theorem I, `S` is `a.partialSum (succ n)`, the sum of
the `succ n` terms `a 0`, …, `a n`. In the two rows for Theorem II, `S` is
`a.partialSum n`, the sum of the `n` terms `a 0`, …, `a (n - 1)`.

**The first index is `0`.** Olmsted's first term is `a_1 = a`, so his
exponent and his multiplier are `n - 1`. Here the first term is `a 0 = c`,
and the term with index `n` is `c + n * d` or `c * r ^ n`. With `n = 0`
the geometric formula reads `a 0 = c * r ^ 0 = c`, for `r = 0` too:
`r ^ 0 = 1` for every `r` (`NaturalNumbers.pow_zero`), as Olmsted notes.

**No subtraction and no division.** The natural numbers have neither, so
each sum formula is written with both sides multiplied out:

* Theorem I has a `½`. Both sides are doubled. The sum is taken to
  `succ n` terms so that Olmsted's `n - 1` becomes `n`.
* Theorem II has `(1 - r^n)/(1 - r)`. From `S (r - 1) = c (r^n - 1)`, move
  the two subtracted terms to the other side: `S * r + c = S + c * r ^ n`.
  This form is true for `r = 1` as well, where it says nothing; the case
  `r = 1` is the last row.

**Natural numbers only.** Olmsted states the definitions and both theorems
for an ordered field, where `d` may be negative and `r` a fraction. Stated
there, `n * d` needs the cast of `n` into the field and `r ^ n` needs a
power of a field element with an exponent in `N`. The cast is `natCast` of
`Aim/Algebra/Archimedean.lean`, with its laws not yet stated; the power is
not written. So this file is about sequences of natural numbers, and the
statements for an ordered field wait for those two.

Mathlib has no predicate for an arithmetic or a geometric sequence. Its
sum formulas are for particular sums and use subtraction:
`Finset.sum_range_id_mul_two` (`(∑ i ∈ range n, i) * 2 = n * (n - 1)`) and
`Nat.geomSum_eq`, `geom_sum_mul`. The names here are the project's own.

Source: Olmsted, *The Real Number System*, §314, Definitions I and II and
Theorems I and II (pp. 39–41).

The two definitions are written. The six statements are written and
their proofs are open. Each sum formula is an induction on `n` with
`partialSum_zero` and `partialSum_succ`.

Throughout, `N` is a system of natural numbers, `B` is a set of elements of
`N`, `a` is a sequence in `B`, and `c`, `d`, `r` and `n` are elements of `N`.
-/

namespace Aim

universe u

namespace Sequence

-- ## The two definitions

/-- The sequence `a` of natural numbers is arithmetic: there are `c` and
`d` with `a n = c + n * d` for every `n`. Then `c` is the first term and
`d` is the common difference. -/
def IsArithmetic {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N} (a : Sequence N B) : Prop :=
  ∃ c d : N, ∀ n : N, a n = c + n * d

/-- The sequence `a` of natural numbers is geometric: there are `c` and `r`
with `a n = c * r ^ n` for every `n`. Then `c` is the first term and `r` is
the common ratio. -/
def IsGeometric {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N} (a : Sequence N B) : Prop :=
  ∃ c r : N, ∀ n : N, a n = c * r ^ n

-- ## Each term from the one before it

/-- A sequence is arithmetic exactly when each term is the one before it
plus a fixed `d`. -/
theorem isArithmetic_iff_succ {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    (a : Sequence N B) :
    a.IsArithmetic ↔ ∃ d : N, ∀ n : N, a (succ n) = a n + d := by
  sorry

/-- A sequence is geometric exactly when each term is the one before it
times a fixed `r`. -/
theorem isGeometric_iff_succ {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    (a : Sequence N B) :
    a.IsGeometric ↔ ∃ r : N, ∀ n : N, a (succ n) = a n * r := by
  sorry

-- ## The sum of an arithmetic sequence (Olmsted, Theorem I)

/-- Twice the sum of the terms `a 0`, …, `a n` of an arithmetic sequence
with first term `c` and common difference `d` is
`2 * (succ n * c) + n * succ n * d`. -/
theorem partialSum_arithmetic {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    {a : Sequence N B} {c d : N} (h : ∀ n : N, a n = c + n * d) (n : N) :
    2 * a.partialSum (succ n) = 2 * (succ n * c) + n * succ n * d := by
  sorry

/-- Twice the sum of the terms `a 0`, …, `a n` of an arithmetic sequence is
the number of terms times the sum of the first term and the last. -/
theorem partialSum_arithmetic_first_last {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    {a : Sequence N B} (h : a.IsArithmetic) (n : N) :
    2 * a.partialSum (succ n) = succ n * (a 0 + a n) := by
  sorry

-- ## The sum of a geometric sequence (Olmsted, Theorem II)

/-- For a geometric sequence with first term `c` and common ratio `r`, and
`S` the sum of its first `n` terms: `S * r + c = S + c * r ^ n`. -/
theorem partialSum_geometric {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    {a : Sequence N B} {c r : N} (h : ∀ n : N, a n = c * r ^ n) (n : N) :
    a.partialSum n * r + c = a.partialSum n + c * r ^ n := by
  sorry

/-- The sum of the first `n` terms of a geometric sequence with first term
`c` and common ratio `1` is `n * c`. -/
theorem partialSum_geometric_of_ratio_one {N : Type u} [SetModel N] [SetModel (N × N)]
    [NaturalNumbers N] {B : Set N}
    {a : Sequence N B} {c : N} (h : ∀ n : N, a n = c * (1 : N) ^ n) (n : N) :
    a.partialSum n = n * c := by
  sorry

end Sequence

end Aim
