/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Balls in a metric space

The open ball with center `x` and radius `r` in a metric space, and the
theorems that hand back a radius: given an element inside a ball, an
interval or an intersection of two balls, a positive radius whose ball stays
inside it.

This file has no declarations yet.

It is meant as a toolkit. A proof in analysis says "take a radius small
enough" in one step; without these theorems that step goes down through
intervals, `abs`, `min` and `<` each time. Stated here once, the step is one
citation. A draft list of statements, compiled in a scratch file on
8 December 2026, is Q34 of `Aim/Topology/Topology/NOTES.md`.

Throughout, `X` is the set of points of a metric space with distances in
`R`, `x`, `y` and `z` are elements of `X`, and `r`, `s` and `ε` are elements
of `R`.

The order of the material is to follow Sutherland, *Introduction to Metric
and Topological Spaces*, chapter 5. The design is in
`architecture/spaces-and-euclidean-notes.md`, step 9 of the order of work.
-/

namespace Aim

universe u v

end Aim
