/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.RealLine.Balls
import Aim.OrderTheory.MinMaxComparisons

/-!
# Open sets of the real line

Two ways to say that a subset `U` of the real line is open, and the theorem
that they agree:

* by intervals: every element of `U` has an open interval about it inside
  `U`;
* by balls: every element of `U` has a ball about it inside `U`.

The real line here is an ordered field `F`.

Nothing here speaks of a topology: no `TopologicalSpace`, no axioms of a
topology, no closure or interior. This file imports order theory and
algebra. It imports nothing from `Aim/Topology/` and nothing from
`Aim/MetricSpaces/`.

The theorem that the two agree is what the field `isOpen_iff_ballOpen` of
`MetricSpaces.RealLine` asks for, in
`Aim/MetricSpaces/Spaces/MetricSpaces.lean`.

No definition or statement is written yet.
-/

namespace Aim

end Aim
