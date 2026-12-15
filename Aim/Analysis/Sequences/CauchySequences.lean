/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.Sequences.Sequences
import Aim.Algebra.Structures.Field

/-!
# Cauchy Sequences

A sequence in an ordered field is a Cauchy sequence when its terms are
eventually as close to each other as we please. The definition does not
mention a limit.

Closeness is measured with the absolute value: the distance from `a m` to
`a n` is `abs (a m - a n)`. No metric space is assumed. The same notion
stated with the distance of a metric space is `MetricSpace.IsCauchy`, in
`Aim/MetricSpaces/Sequence/CauchySequence.lean`. The two are kept apart on
purpose; no theorem joins them yet.

Throughout, `N` is a system of natural numbers, `R` is an ordered field,
`a` is a sequence in `R`, `ε` is an element of `R`, and `k`, `m` and `n`
are indices.

This file holds the definition and no statement about it.

Source: Abbott, *Understanding Analysis*, Definition 2.6.1 (p. 66).
-/

namespace Aim

universe u w

namespace Sequence

/-- The sequence `a` is a Cauchy sequence: for every `ε > 0` there is an
index `k` such that `abs (a m - a n) < ε` whenever `k ≤ m` and `k ≤ n`. -/
def IsCauchy {N : Type w} [NaturalNumbers N] {R : Type u} [OrderedField R]
    (a : Sequence N R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ k : N, ∀ m n : N, k ≤ m → k ≤ n → abs (a m - a n) < ε

end Sequence

end Aim
