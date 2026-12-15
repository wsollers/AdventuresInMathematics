/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.RealLine.Bounds.Bounds
import Aim.Analysis.RealLine.Bounds.BoundsAlgebra
import Aim.Analysis.RealLine.Balls
import Aim.Analysis.RealLine.OpenSets

/-!
# Real Line Module Aggregator

Exports:

* `Bounds/Bounds.lean`: the names `IsSup` and `IsInf`, and the Completeness
  Property.
* `Bounds/BoundsAlgebra.lean`: the arithmetic of bounds and suprema of
  subsets of the real line.
* `Balls.lean`: the ε-neighborhood of an element of the real line.
* `OpenSets.lean`: a set open by intervals, a set open by balls, and that
  the two agree.

The real line is an ordered field `R`, with the distance `abs (x - y)`.
The folder imports order theory and algebra, and nothing from
`Aim/Topology/` or `Aim/MetricSpaces/`.
-/
