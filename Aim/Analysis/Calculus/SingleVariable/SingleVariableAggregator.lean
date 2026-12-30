/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Analysis.Calculus.SingleVariable.Secant.Secant

/-!
# Calculus of One Variable Module Aggregator

Exports the calculus of functions of one variable: a function from a field
`F` to `F`, or from a set of elements of `F` to a set of elements of `F`.
The plane is where the graph of such a function is drawn. The function is
defined on the field.

* `Secant/Secant.lean`: the secant to a function through two points of its
  graph, its slope, the secant as a function and as a set of points.

Calculus is divided by the domain of the function. The notions of this
folder are stated in the form of a first calculus book. One of them is
joined to a more general notion by a theorem, when the general notion is in
the repository. The difference quotient `(f b - f a) / (b - a)` divides by an
element of the domain, so it has no form for a function of several variables.
-/
