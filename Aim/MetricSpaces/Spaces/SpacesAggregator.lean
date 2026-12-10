/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces
import Aim.MetricSpaces.Spaces.BundledMetricSpace
import Aim.MetricSpaces.Spaces.MetricCoordinateSpaces
import Aim.MetricSpaces.Spaces.MetricBalls
import Aim.MetricSpaces.Spaces.MetricSubsets
import Aim.MetricSpaces.Spaces.MetricPointLike
import Aim.MetricSpaces.Spaces.MetricIsometries

/-!
# Metric Spaces: Spaces Module Aggregator

Exports:

* `MetricSpaces.lean`: the class `MetricSpace`, which carries its topology,
  and the real line.
* `BundledMetricSpace.lean`: the pair of a set and a metric on it; the
  carrier of a pair is a metric space by an instance.
* `MetricCoordinateSpaces.lean`: the vectors with `n` entries with the
  maximum distance and with the taxicab distance.
* `MetricBalls.lean`: open and closed balls.
* `MetricSubsets.lean`: bounded sets, diameter, and the distance between
  sets.
* `MetricPointLike.lean` and `MetricIsometries.lean`: no declarations yet.

Nothing here is stated about sequences, convergence or continuity
(10 December 2026).
-/
