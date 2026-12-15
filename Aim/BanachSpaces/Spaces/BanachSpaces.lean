/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NormedSpaces.Spaces.NormedSpaces

/-!
# Banach Spaces

A Banach space: a normed space that is complete as a metric space, with the
metric determined by its norm.

This file has no declarations yet. What goes here is to be written in by
the user.

Complete is a property of the metric space and adds no operation. The
standard definition is that a metric space is complete if and only if every
Cauchy sequence in it converges in the space (Ó Searcóid, *Metric Spaces*,
section 10.2, page 167).

The normed space is the class `NormedSpace`, in
`Aim/NormedSpaces/Spaces/NormedSpaces.lean`. Two things are missing before a
Banach space can be defined here:

* a normed space as a metric space. The metric determined by a norm exists
  as a value (`Norm.inducedMetric`), and a normed space is not yet declared
  to be a metric space;
* convergence and completeness of a metric space. A Cauchy sequence in a
  metric space is defined (`MetricSpace.IsCauchy`, in
  `Aim/MetricSpaces/Sequence/CauchySequence.lean`, 14 December 2026).
  `Aim/MetricSpaces` does not yet say when a sequence converges or when a
  space is complete. A `ConvergesTo`, an `IsCauchy` and an `IsComplete` on
  the pair of a set and a metric, indexed by Lean's `Nat`, are in
  `CantorBaire.lean` at the root of the repository, which the project does
  not import.

No source for the definition of a Banach space has been chosen. A search of
the library's copy of Ó Searcóid finds the definition of complete and no
use of the name "Banach space".

Throughout, `V` is the set of vectors of a normed space over `F`, and `v`
and `w` are elements of `V`.
-/

namespace Aim

universe u v

end Aim
