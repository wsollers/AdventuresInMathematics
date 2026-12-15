/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Sequence.Sequence
import Aim.MetricSpaces.Sequence.CauchySequence

/-!
# Metric Spaces: Sequence Module Aggregator

Exports:

* `Sequence.lean`: a sequence in a metric space, indexed by a system of
  natural numbers.
* `CauchySequence.lean`: a Cauchy sequence in a metric space, stated with
  the distance of the space.

The sequences of an ordered field, stated with the absolute value, are
under `Aim/Analysis/Sequences/`. Each folder has its own definition of a
sequence and of a Cauchy sequence; the duplication is intended.
-/
