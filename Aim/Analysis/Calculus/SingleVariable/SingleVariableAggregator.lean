/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.Euclidean.Euclidean
import Aim.Analysis.Calculus.SingleVariable.Secant.Secant

/-!
# Calculus of One Variable Module Aggregator

In single-variable calculus, `R` is a complete ordered field and `A` and `B`
are subsets of the real line. A function `f : Function A B` has a graph
`f.graph` whose points lie in the real plane `R2 R`. Use `open scoped Aim.R2`
for Euclidean distance and the topology it induces.

`Secant/Secant.lean` gives the line through two distinct graph points
and its slope, the average rate of change. Its algebraic statements also
apply over fields without an order.
-/
