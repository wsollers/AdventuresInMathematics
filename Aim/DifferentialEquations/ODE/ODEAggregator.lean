/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.DifferentialEquations.ODE.FirstOrder.FirstOrder
import Aim.DifferentialEquations.ODE.LinearHigherOrder.LinearHigherOrder
import Aim.DifferentialEquations.ODE.Systems.Systems
import Aim.DifferentialEquations.ODE.ExistenceUniqueness.ExistenceUniqueness
import Aim.DifferentialEquations.ODE.Qualitative.Qualitative
import Aim.DifferentialEquations.ODE.Series.Series
import Aim.DifferentialEquations.ODE.Laplace.Laplace

/-!
# Ordinary Differential Equations Module Aggregator

Exports the ordinary differential equations scaffold, in the order the
subject is usually taught: first-order equations, linear equations of higher
order, systems, existence and uniqueness, qualitative theory, series
solutions, and the Laplace transform.

Each subfolder holds one placeholder file. A subfolder gets its own
aggregator when it gets a second file.
-/
