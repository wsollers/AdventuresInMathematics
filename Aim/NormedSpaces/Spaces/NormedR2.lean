/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NormedSpaces.Spaces.NormedSpaces
import Aim.Algebra.CoordinateSpace.R2
import Aim.Analysis.Euclidean.Euclidean

/-!
# The first normed space: `R2`

`R2 F` is the set of vectors with two entries in a complete ordered field
`F`. It is a vector space over `F` (`VectorSpaces.R2`, in
`Aim/Algebra/CoordinateSpace/R2.lean`). This file makes it a normed space.
It is the first normed space of the project and the default one.

The norm is the Euclidean norm, `Vector.euclideanNorm` in
`Aim/Analysis/Euclidean/Euclidean.lean`: the square root of `dot v v`, the
dot product of `v` with itself. For two entries that is the norm
`x ↦ √(x₁² + x₂²)` of Ó Searcóid, *Metric Spaces*, Example 1.7.4, page 17.
The square root is borrowed (`Aim/Borrowed/SquareRoot.lean`), so the
instance is `noncomputable`.

The four axioms are open. The triangle inequality is the hard one: it
rests on the Cauchy–Schwarz inequality.

So "let `v` be a vector of `R2`" is `(v : R2 F)`, its length is `norm v`,
and the theorems proved for every normed space apply to it.
-/

namespace Aim

universe u

/-- `R2` with the Euclidean norm is a normed space over its field of
scalars. -/
noncomputable instance NormedSpaces.R2 {F : Type u} [SetModel F] [CompleteOrderedField F] :
    NormedSpace (R2 F) F where
  norm := Vector.euclideanNorm
  norm_nonneg := by sorry
  norm_smul := by sorry
  norm_eq_zero_iff := by sorry
  norm_add_le := by sorry

end Aim
