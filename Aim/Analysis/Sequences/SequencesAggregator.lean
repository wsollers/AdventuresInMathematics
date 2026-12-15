/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.Sequences.Sequences
import Aim.Analysis.Sequences.CauchySequences
import Aim.Analysis.Sequences.FiniteSequences
import Aim.Analysis.Sequences.PartialSums
import Aim.Analysis.Sequences.Progressions

/-!
# Sequences Module Aggregator

Exports:

* `Sequences.lean`: a sequence, indexed by a system of natural numbers.
* `CauchySequences.lean`: a Cauchy sequence in an ordered field, stated
  with the absolute value.
* `FiniteSequences.lean`: a finite sequence, and the first `m` terms of a
  sequence.
* `PartialSums.lean`: the sum and the product of the first `n` terms of a
  sequence.
* `Progressions.lean`: arithmetic and geometric sequences of natural
  numbers, and the sums of their first terms.

The sequences of a metric space, stated with its distance, are under
`Aim/MetricSpaces/Sequence/`.
-/
