/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Euclidean Space

Scaffold for the coordinate space with its standard geometry: that the dot
product of a vector with itself is nonnegative and is zero only for the zero
vector, the length of a vector, the distance between two points, angles and
projections.

These need the order of the scalars, and the length needs a square root, so
they are stated over a complete ordered field. The tuples and their
coordinate operations are in `Aim/Algebra/CoordinateSpace`, and the general
definition of a metric space is in `Aim/MetricSpaces`.

This file has no declarations. Whether Euclidean space is a type of its own
wrapped around the coordinate space is not settled; see
`architecture/spaces-and-euclidean-notes.md`.
-/

namespace Aim

end Aim
