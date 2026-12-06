/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Coordinate Space

Scaffold for the coordinate space over a field: tuples with `n` coordinates,
the zero vector, the standard coordinate vectors, addition, negation and
scalar multiplication. The dot product as a sum of products and the cross
product belong here as well. Everything in this folder holds over any field.

Whatever needs the order or the completeness of the scalars is elsewhere.
Lengths, angles and the Euclidean distance are in `Aim/Analysis/Euclidean`,
and the general definition of a distance is in `Aim/MetricSpaces`. Linear
algebra theory (subspaces, span, independence, bases, linear maps) is in
`Aim/Algebra/FiniteVectorSpaces`.

This file replaces the former top-level `Aim/Vectors` scaffold and has no
declarations. The representation of a tuple and the name of the type are
not settled; see `architecture/spaces-and-euclidean-notes.md`.
-/

namespace Aim

end Aim
