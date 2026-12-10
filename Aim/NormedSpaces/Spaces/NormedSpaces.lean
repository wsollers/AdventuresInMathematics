/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.NormedSpaces.Norms.Norm
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Normed Spaces

A normed space: a vector space `X` for which a norm has been specified.

The class `NormedSpace X R` holds the norm and its four axioms. They are
the fields of the structure `Norm X R` in
`Aim/NormedSpaces/Norms/Norm.lean`, with the same names and the same
statements. "Let `X` be a normed space over `R`" is written
`[OrderedField R] [AddCommGroup X] [VectorSpace R X] [NormedSpace X R]`,
and the norm of `x` is `norm x`.

The first normed space is `NormedSpaces.R2`, in `NormedR2.lean`.

The source is Ó Searcóid, *Metric Spaces*, section 1.7, pages 16 and 17,
where the name is "normed linear space".

* `V` equipped with a norm is called a normed linear space. To specify the
  norm, the space is written `(V, ‖·‖)` (Definition 1.7.1).
* A normed linear space is always regarded as a metric space with the
  metric determined by the norm, which sends `(v, w)` to `‖v - w‖`
  (Theorem 1.7.2 and Definition 1.7.3).

So a normed space is a vector space and a metric space at once, and this
file imports both `Aim/Algebra/Structures/VectorSpace.lean` (through
`Norm.lean`) and `Aim/MetricSpaces/Spaces/MetricSpaces.lean`. A metric space
carries its topology, so `Aim/Topology` comes with it.

The class does not store a metric, and a normed space is not yet declared
to be a metric space. The metric determined by its norm is
`NormedSpace.toNorm.inducedMetric`, a value of the structure `Metric`. The
form with the metric stored in the normed space, as the topology is stored
in a metric space, is recorded as recommended and not confirmed in
`architecture/spaces-and-euclidean-notes.md`, under "Decisions of
7 December 2026".

In the declarations, `X` is the set of vectors of a normed space over `R`,
`x` and `y` are elements of `X`, and `r` is a scalar, an element of `R`.
-/

namespace Aim

universe u v

/-- A normed space: a vector space `X` over `R` for which a norm with values
in `R` has been specified.

"Let `X` be a normed space over `R`" is written
`[OrderedField R] [AddCommGroup X] [VectorSpace R X] [NormedSpace X R]`,
and the norm of `x` is `norm x`.

`R` is an `outParam`: the set `X` fixes the field of scalars. Without it
`norm x = 1` does not say where `1` lives. -/
class NormedSpace (X : Type u) (R : outParam (Type v)) [OrderedField R] [AddCommGroup X]
    [VectorSpace R X] where
  /-- The norm: `norm x` is the length of `x`. -/
  norm : X → R
  /-- A norm is never negative. -/
  norm_nonneg : ∀ x : X, norm x ≥ 0
  /-- The norm of a scalar multiple: the absolute value of the scalar times
  the norm of the vector. -/
  norm_smul : ∀ x : X, ∀ r : R, norm (r • x) = abs r * (norm x)
  /-- The zero vector is the only vector of norm zero. -/
  norm_eq_zero_iff : ∀ x : X, (norm x) = 0 ↔ x = 0
  /-- The triangle inequality. -/
  norm_add_le : ∀ x y : X, norm (x + y) ≤ norm x + norm y

-- `norm x` can be written without the prefix `NormedSpace.`.
export NormedSpace (norm)

/-- The norm of a normed space as a value of the structure `Norm`, so that
what is stated for a `Norm` applies to it: the metric determined by the norm
of a normed space is `NormedSpace.toNorm.inducedMetric`. -/
def NormedSpace.toNorm {X : Type u} {R : Type v} [OrderedField R] [AddCommGroup X]
    [VectorSpace R X] [NormedSpace X R] : Norm X R where
  norm := norm
  norm_nonneg := NormedSpace.norm_nonneg
  norm_smul := NormedSpace.norm_smul
  norm_eq_zero_iff := NormedSpace.norm_eq_zero_iff
  norm_add_le := NormedSpace.norm_add_le

end Aim
