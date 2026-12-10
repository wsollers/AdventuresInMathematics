/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NormedSpaces.Norms.NormsAggregator
import Aim.NormedSpaces.Spaces.SpacesAggregator

/-!
# Normed Spaces Module Aggregator

Exports the subfolders of `Aim/NormedSpaces`:

* `Norms/`: what a norm is, the theorems about every norm, and examples of
  norms. It imports the vector space and the metric, and does not import
  `Aim/Topology`.
* `Spaces/`: the class `NormedSpace`, a vector space for which a norm has
  been specified, and the first normed space, `NormedSpaces.R2`. It imports
  `Aim/MetricSpaces/Spaces`, and `Aim/Topology` with it; `NormedR2.lean`
  also imports the Euclidean norm from `Aim/Analysis/Euclidean`.

The layout is the one of `Aim/MetricSpaces`, with `Norms/` in the place of
`Metric/`. Vector spaces and metrics come first; normed spaces are built on
the two, and Banach spaces (`Aim/BanachSpaces`) on normed spaces.

The folders were added on 10 December 2026 at the user's word.
-/
