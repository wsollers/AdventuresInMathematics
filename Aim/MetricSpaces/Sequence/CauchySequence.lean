/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Sequence.Sequence

/-!
# Cauchy Sequences in a Metric Space

A sequence in a metric space is a Cauchy sequence when its terms are
eventually as close to each other as we please, the distance being the
distance of the space. The definition does not mention a limit.

A sequence in `X` is `MetricSpace.Sequence N X`, defined in `Sequence.lean`
of this folder: a function from a system of natural numbers `N` to `X`.

The same notion for a sequence in an ordered field, stated with the
absolute value and with no metric space, is `Sequence.IsCauchy`, in
`Aim/Analysis/Sequences/CauchySequences.lean`. The duplication is intended
(14 December 2026): analysis books give the definition first for numbers
and meet it again later in a metric space. This folder does not import
`Aim/Analysis`, and no theorem joins the two notions yet.

Throughout, `X` is the set of points of a metric space with distances in
`R`, `N` is a system of natural numbers, `a` is a sequence in `X`, `ε` is an
element of `R`, and `k`, `m` and `n` are indices.

This file holds the definition and no statement about it.

Source: Sutherland, *Introduction to Metric and Topological Spaces*,
Definition 6.27 (p. 68). Ó Searcóid, *Metric Spaces*, Definition 6.8.1
(p. 94), states it another way: for every radius there is a ball of that
radius that includes a tail of the sequence. That form is not written here.
-/

namespace Aim

universe u v w

namespace MetricSpace

/-- The sequence `a` in the metric space `X` is a Cauchy sequence: for every
`ε > 0` there is an index `k` such that `dist (a m) (a n) < ε` whenever
`k ≤ m` and `k ≤ n`. -/
def IsCauchy {N : Type w} [NaturalNumbers N] {X : Type u} [SetModel X] [SetModel (Set X)] {R : Type v} [OrderedField R]
    [M : MetricSpace X R] (a : Sequence N X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ k : N, ∀ m n : N, k ≤ m → k ≤ n → dist (a m) (a n) < ε

end MetricSpace

end Aim
