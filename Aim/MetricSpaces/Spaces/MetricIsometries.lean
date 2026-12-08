/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Isometries of metric spaces

An isometry is a function from one metric space to another that keeps
distances: the distance from `f x` to `f y` equals the distance from `x` to
`y`, for all `x` and `y`. The image of `f` is then called an isometric copy
of the first space. An isometry is injective. This is Ó Searcóid, *Metric
Spaces*, section 1.4, Definition 1.4.1, page 11.

This file has no declarations yet. What goes here is to be written in by
the user. The design, `architecture/spaces-and-euclidean-notes.md`, names
one isometry to state: the one between the line and one-coordinate
Euclidean space.

Throughout, `X` and `Y` are the sets of points of two metric spaces with
distances in `R`, `f` is a function from `X` to `Y`, and `x` and `y` are
elements of `X`.
-/

namespace Aim

universe u v

end Aim
