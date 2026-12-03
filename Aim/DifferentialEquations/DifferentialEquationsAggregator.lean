/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.DifferentialEquations.ODE.ODEAggregator

/-!
# Differential Equations Module Aggregator

A differential equation states a relation between an unknown function and
its derivatives. To solve it is to find the functions that satisfy the
relation, or to say how they behave when no formula for them exists.

Prerequisites. This subject has two parents, which is why it is a sibling
of analysis and not a part of it:

* analysis (`Aim/Analysis`): limits, differentiation, integration, and the
  contraction mapping theorem;
* linear algebra (`Aim/Algebra/FiniteVectorSpaces`): eigenvalues and the
  matrix exponential.

Each theorem has one home. The contraction mapping theorem belongs to
analysis; Picard's existence theorem belongs to `ODE/ExistenceUniqueness`
and cites it. The matrix exponential belongs to linear algebra and is cited
from `ODE/Systems`.

Layout. `ODE/` holds ordinary differential equations. Partial differential
equations and delay equations will be siblings of `ODE/` when they are
started. Fourier series and transforms serve both ordinary and partial
differential equations and will be a subject of their own.

Exports the ordinary differential equations scaffold. These are
organizational placeholders, not implemented mathematics.
-/
