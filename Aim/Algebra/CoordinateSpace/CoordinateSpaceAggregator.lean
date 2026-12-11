/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.CoordinateSpace.CoordinateSpace
import Aim.Algebra.CoordinateSpace.VectorOperations
import Aim.Algebra.CoordinateSpace.R2
import Aim.Algebra.CoordinateSpace.R3
import Aim.Algebra.CoordinateSpace.Examples

/-!
# Coordinate Space Module Aggregator

Exports:

* `CoordinateSpace.lean`: `Vector F n`, the entry `v[i]`, the coordinate spaces `Rn`, `R1`,
  `R2` and `R3`, the standard basis vectors, the dot product and the cross
  product.
* `VectorOperations.lean`: addition, negation, subtraction and scalar
  multiplication of vectors, and their laws.
* `R2.lean`: `R2` as an abelian group and as a vector space,
  `VectorSpaces.R2`.
* `R3.lean`: the same for `R3`, `VectorSpaces.R3`.
* `Examples.lean`: worked examples with particular vectors, with a section
  for `R3`.
-/
