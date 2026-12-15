/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NumberSystems.NaturalNumbers.Interface.NaturalNumbers

/-!
# Sequences

A sequence in `X` is a function from the natural numbers to `X`: the term
with index `n` of the sequence `a` is `a n`.

The natural numbers are the project's own. `N` is any system of natural
numbers, `[NaturalNumbers N]`, and not Lean's `Nat` (decided on 10 December
2026). The first index is `0`.

`Sequence N X` is an `abbrev` for the function type `N → X`. So a sequence
is applied to an index as a function is, and what is stated for a function
holds for a sequence with nothing to convert: `range a` is the set of terms
of `a`, and `Monotone a` says that `a` is rising.

The sequences studied in this folder have their terms in an ordered field,
and distance is measured there with the absolute value: `abs (x - y)`. The
same notions stated with the distance of a metric space are under
`Aim/MetricSpaces/Sequence/`, which has its own definition of a sequence,
`MetricSpace.Sequence`, and of a Cauchy sequence. The duplication is
intended (14 December 2026): analysis books define both first for numbers
and meet them again later in a metric space.

This file holds the definition of a sequence and nothing else. The Cauchy
sequences are in `CauchySequences.lean`. Not yet stated in this folder:
convergence, the limit laws, the squeeze theorem, monotone convergence,
subsequences, the Bolzano–Weierstrass theorem, `lim sup` and `lim inf`, and
the Cauchy criterion.

Source: Abbott, *Understanding Analysis*, Definition 2.2.1 (p. 42): "A
sequence is a function whose domain is N."
-/

namespace Aim

universe u w

/-- A sequence in `X`, indexed by the system of natural numbers `N`: a
function from `N` to `X`. The term with index `n` of the sequence `a` is
`a n`. -/
abbrev Sequence (N : Type w) [NaturalNumbers N] (X : Type u) : Type (max w u) :=
  N → X

end Aim
