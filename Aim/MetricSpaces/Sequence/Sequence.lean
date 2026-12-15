/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces
import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers

/-!
# Sequences in a Metric Space

A sequence in `X` is a function from the natural numbers to `X`: the term
with index `n` of the sequence `a` is `a n`.

The natural numbers are the project's own. `N` is any system of natural
numbers, `[NaturalNumbers N]`, and not Lean's `Nat` (decided on 10 December
2026). The first index is `0`.

`MetricSpace.Sequence N X` is an `abbrev` for the function type `N → X`. So
a sequence is applied to an index as a function is, and what is stated for
a function holds for a sequence with nothing to convert.

This is the second definition of a sequence in the project, and the
duplication is intended (14 December 2026). Analysis books define a
sequence and a Cauchy sequence first for numbers, with the absolute value,
and meet them again later in a metric space. So the folder
`Aim/Analysis/Sequences/` has `Sequence` and `Sequence.IsCauchy`, and this
folder has `MetricSpace.Sequence` and `MetricSpace.IsCauchy`. This folder
does not import `Aim/Analysis`. Both definitions of a sequence are an
`abbrev` for `N → X`, so a sequence written with one name is accepted
where the other is asked for.

The definition does not mention the distance: a sequence in a metric space
is a sequence in its set of points. The distance enters with the notions
stated about a sequence, the first being `MetricSpace.IsCauchy` in
`CauchySequence.lean`.

Where both `Aim` and `Aim.MetricSpace` are opened, the bare name `Sequence`
has two meanings and Lean asks which is meant. Write `MetricSpace.Sequence`
or `Aim.Sequence` there. Inside `namespace MetricSpace` the bare name is
this one.

Source: Ó Searcóid, *Metric Spaces*, Definition B.18.1 (p. 268): a function
into `X` is a sequence in `X` when its domain is an enumeratively ordered
infinite set. Here the domain is always a system of natural numbers.
-/

namespace Aim

universe u w

namespace MetricSpace

/-- A sequence in `X`, indexed by the system of natural numbers `N`: a
function from `N` to `X`. The term with index `n` of the sequence `a` is
`a n`. -/
abbrev Sequence (N : Type w) [NaturalNumbers N] (X : Type u) : Type (max w u) :=
  N → X

end MetricSpace

end Aim
