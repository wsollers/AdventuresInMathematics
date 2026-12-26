/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Metric.MetricAggregator
import Aim.MetricSpaces.Spaces.SpacesAggregator
import Aim.MetricSpaces.Sequence.SequenceAggregator

/-!
# Metric Spaces Module Aggregator

Exports the subfolders of `Aim/MetricSpaces`:

* `Metric/`: what a metric is, the theorems about every metric, and examples
  of metrics. It does not import `Aim/Topology`.
* `Spaces/`: the class `MetricSpace`, which carries its topology, and the
  named metric spaces; balls; subsets of a metric space; point functions
  and pointlike functions; and isometries. It imports `Aim/Topology`.
* `Sequence/`: sequences in a metric space, stated with its distance. So
  far the definition of a Cauchy sequence (14 December 2026). A sequence is
  defined in `Aim/Sequences/`. The Cauchy sequences of an ordered field,
  stated with the absolute value, are under `Aim/Analysis/Sequences/`.

Convergence and continuity are not part of this folder for now.
-/
