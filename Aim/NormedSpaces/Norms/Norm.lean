/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.VectorSpace
import Aim.MetricSpaces.Metric.Metric

/-!
# Norms

What a norm on a vector space is, the theorems that hold for every norm,
and examples of norms.

The structure `Norm X R` is written by the user. Its fields have Mathlib's
names (`norm`, `norm_nonneg`, `norm_smul`, `norm_add_le`), except
`norm_eq_zero_iff`, which is Mathlib's `norm_eq_zero` with the `iff` that
this project puts in the name of every `↔` statement.

`Norm.inducedMetric` is the metric determined by a norm: the distance from
`x` to `y` is the norm of `x + -y`. That it is a metric is Theorem 1.7.2,
and its five parts are open. An abelian group has no `-` of its own in this
project yet, so the difference is written `x + -y`.

A norm is a length function on a vector space. The source is Ó Searcóid,
*Metric Spaces*, section 1.7, pages 16 and 17.

* A norm on `V` is a function `‖·‖` from `V` to the real numbers such that,
  for all `v` and `w` in `V` and every scalar `a`: `‖v‖ ≥ 0`, with equality
  if and only if `v = 0`; `‖a • v‖ = |a| * ‖v‖`; and
  `‖v + w‖ ≤ ‖v‖ + ‖w‖`, the triangle inequality (Definition 1.7.1).
* The function that sends `(v, w)` to `‖v - w‖` is a metric on `V`
  (Theorem 1.7.2). It is called the metric determined by the norm
  (Definition 1.7.3).

The book takes the scalars to be the real or the complex numbers. The
project has real scalars only so far, written as an ordered field `F`.

A normed space is a vector space together with a norm on it. Normed spaces
are not defined here; they are in `Aim/NormedSpaces/Spaces`.

This file is the counterpart of `Aim/MetricSpaces/Metric/Metric.lean`. It
needs a vector space (`Aim/Algebra/Structures/VectorSpace.lean`) and, for
the metric determined by a norm, the structure `Metric`. It needs no
topological space, so it does not import `Aim/Topology`.

Throughout, `V` is the set of vectors of a vector space over `F`, `v` and
`w` are elements of `V`, and `a` is a scalar, an element of `F`.
-/

namespace Aim

universe u v
structure Norm (X : Type u) (R : Type v) [OrderedField R] [AddCommGroup X] [VectorSpace R X] where

  norm : X → R

  norm_nonneg : ∀ x : X, norm x ≥ 0

  norm_smul : ∀ x : X, ∀ r : R, norm (r • x) = abs r * (norm x)

  norm_eq_zero_iff : ∀ x : X, (norm x) = 0 ↔ x = 0

  norm_add_le : ∀ x y : X, norm (x + y) ≤ norm x + norm y

/-- The metric determined by a norm, also called the metric induced by the
norm: the distance from `x` to `y` is the norm of `x + -y`, the difference
of `x` and `y`.

Ó Searcóid, *Metric Spaces*, Theorem 1.7.2 and Definition 1.7.3, pages 16
and 17. The five fields below are the theorem: each says that this distance
has one of the properties of a metric. They are open. -/
def Norm.inducedMetric {X : Type u} {R : Type v} [OrderedField R] [AddCommGroup X]
    [VectorSpace R X] (n : Norm X R) : Metric X R where
  dist x y := n.norm (x + -y)
  dist_self := by sorry
  dist_nonneg := by sorry
  eq_of_dist_eq_zero := by sorry
  dist_triangle := by sorry
  dist_comm := by sorry

end Aim
