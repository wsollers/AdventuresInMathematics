import Aim.Sequences.Sequences
import Aim.Sequences.FiniteSequences
import Aim.Sequences.RecursiveSequences
import Aim.Sequences.PartialSums
import Aim.Sequences.Progressions

/-!
# Sequences

This folder comes after functions and the natural numbers, and before
order, analysis and metric spaces. Exports:

* `Sequences.lean`: a sequence in a set, as a `Function` from the natural
  numbers.
* `FiniteSequences.lean`: a finite sequence, and the first `m` terms of a
  sequence.
* `RecursiveSequences.lean`: a sequence given by its first term and a step.
* `PartialSums.lean`: the sum and the product of the first `n` terms of a
  sequence.
* `Progressions.lean`: arithmetic and geometric sequences of natural
  numbers, and the sums of their first terms.

The last three use the recursion theorem. The Cauchy sequences are in
`Aim/Analysis/Sequences/` and `Aim/MetricSpaces/Sequence/`.
-/
