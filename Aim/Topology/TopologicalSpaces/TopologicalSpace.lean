/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Topology.Topology.Topology
import Aim.SetTheory.Powerset
import Aim.SetTheory.Theorems.Powerset
import Aim.SetTheory.Theorems.Membership
import Aim.OrderTheory.Intervals
import Aim.Algebra.Numerals
import Aim.OrderTheory.Between
import Aim.Algebra.Theorems.OrderedField.Signs
import Aim.Algebra.Theorems.OrderedField.Subtraction
/-!
# Topological Spaces

Spaces equipped with a topology, open and closed sets, bases and subbases,
interior, closure, boundary, limit points, and Hausdorff ($T_2$) separation.
This file is a scaffold; no definitions or theorems are written yet.

A topology is a collection of subsets and needs no distance. Metric spaces
are in `Aim/MetricSpaces`; the theorem that the open sets of a metric space
form a topology joins the two.
-/

namespace Aim

universe u

/-- A topological space: a set `X` for which a topology has been specified. -/
class TopologicalSpace (X : Type u) where
  opens : Collection X
  isTopology : IsTopology opens

/-- A subset `U` of `X` is open: it belongs to the topology. -/
def TopologicalSpace.IsOpen {X : Type u} [TopologicalSpace X] (U : Set X) : Prop :=
  U ∈ opens

/-- The usual topology of the line: a set is open when each of its points
has an open interval around it inside the set.

It is a `def` and not an `instance`: the line gets its topology from its
metric space, `MetricSpaces.RealLine`, which uses this definition.

`@[reducible]` tells Lean that the name is an abbreviation it may always
look inside. Lean asks for it on a definition whose type is a class,
because when Lean looks up a class by itself it does not look inside an
ordinary `def`. -/
@[reducible] def TopologicalSpaces.RealLine {R : Type u} [OrderedField R] : TopologicalSpace R where
  opens := { U : Set R | ∀ x, x ∈ U →
    ∃ a b : R, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U }
  isTopology := by
    constructor
    case empty_mem =>
      intro x hx
      trivial -- empty set is vacuously a member of everything
    case univ_mem =>
      rw [Set.mem_setOf_iff]
      intro x hx
      refine ⟨x - 1, x + 1, ?_, ?_ ⟩
      . -- between
          unfold StrictlyBetween
          constructor
          . -- lhs
            rw [sub_lt_iff_lt_add]
            exact lt_add_one x
          . -- rhs
            exact lt_add_one x
      . -- sorry
        intro r hr
        rw [Set.univ]
        trivial
    case sUnion_mem =>
      intro c hc
      rw [Set.mem_setOf_iff]
      intro x hx
      rw [Set.mem_sUnion_iff] at hx
      obtain ⟨V, hVC, hxV⟩ := hx
      have hV := hc hVC
      rw [Set.mem_setOf_iff] at hV
      obtain ⟨a, b, hab, hIooV⟩ := hV x hxV
      refine ⟨a, b, hab, ?_⟩
      intro y hy
      exact Set.mem_sUnion_iff.mpr ⟨V, hVC, hIooV hy⟩
    case inter_mem =>    -- redo when finte is avail

      sorry


end Aim
