/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Geometry.AnalyticGeometry.Lines.LineGraphs

/-!
# Hilbert's plane incidence properties

In the coordinate plane over a field, points are ordered pairs and lines
are graphs satisfying `Graph.IsLine`. Incidence means membership. We prove
the incidence properties from these definitions, combining existence and
uniqueness in the first statement.
-/

namespace Aim

universe u

/-- Two distinct points lie on exactly one line. -/
theorem existsUnique_line_through_two_points {F : Type u} [Field F]
    [SetModel F] [SetModel (F × F)] (p q : F × F) (p_ne_q : p ≠ q) :
    ∃ L : Graph F F, L.IsLine ∧ p ∈ L ∧ q ∈ L ∧
        ∀ M : Graph F F, M.IsLine → p ∈ M → q ∈ M → M = L := by
    sorry

/-- Every line contains at least two distinct points. -/
theorem Graph.IsLine.exists_two_points {F : Type u} [Field F]
    [SetModel F] [SetModel (F × F)] {L : Graph F F} (L_isLine : L.IsLine) :
    ∃ p q : F × F, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
    sorry

/-- There are three distinct points that lie on no common line. -/
theorem exists_three_noncollinear_points {F : Type u} [Field F]
    [SetModel F] [SetModel (F × F)] :
    ∃ p q r : F × F, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        ¬ ∃ L : Graph F F, L.IsLine ∧ p ∈ L ∧ q ∈ L ∧ r ∈ L := by
    sorry

end Aim
