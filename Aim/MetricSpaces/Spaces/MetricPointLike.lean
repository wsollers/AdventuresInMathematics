/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetricSpaces.Spaces.MetricSpaces

/-!
# Point functions and pointlike functions

This file has no declarations yet. What goes here is to be written in by
the user.

The material is Ó Searcóid, *Metric Spaces*, section 1.2, pages 8 to 10. A
metric is a function of two elements. A point function is a function of one
element that is made from the metric, and the point functions together hold
the same information as the metric.

* The point function at `z` sends each `x` to the distance from `z` to `x`
  (Definition 1.2.1).
* Two elements with the same point function are equal, so sending `z` to
  its point function is a bijection from the space onto the set of its
  point functions (Theorem 1.2.2).
* Write `p` for the point function at `z`. Then
  `p b - p a ≤ dist a b ≤ p b + p a` for all `a` and `b`, and `p z = 0`
  (Theorem 1.2.4).
* A pointlike function is a function `u` whose values are not negative and
  which has the first of those two properties:
  `u a - u b ≤ dist a b ≤ u a + u b` for all `a` and `b` (Definition 1.2.5).
* A function is a point function exactly when it is pointlike and takes the
  value `0` at some element. That element is the only one it is the point
  function at (Theorem 1.2.6).

Throughout, `X` is the set of points of a metric space with distances in
`R`, `z`, `w`, `x`, `a` and `b` are elements of `X`, and `u` is a function
from `X` to `R`.
-/

namespace Aim

universe u v

end Aim
