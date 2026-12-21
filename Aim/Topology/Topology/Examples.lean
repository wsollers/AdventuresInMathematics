/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Topology.Topology.Topology
import Aim.SetTheory.Powerset
import Aim.SetTheory.Theorems.Powerset
import Aim.OrderTheory.Intervals
import Aim.Algebra.Numerals
/-!
# Topologies: Examples

Worked examples for `Aim/Topology/Topology/Topology.lean`: particular
collections shown to be topologies, and particular sets shown to be open in
them.

This file has no examples yet.
-/

namespace Aim

universe u

def SampleTopology_01 {R : Type u} [SetModel R] [SetModel (Set R)] [OrderedField R] : Collection R :=
  𝒫 (Set.univ : Set R)

example {R : Type u} [SetModel R] [SetModel (Set R)] [OrderedField R] :
    IsOpen (SampleTopology_01 : Collection R) (Set.Ioo (0 : R) 1) := by
  unfold IsOpen
  unfold SampleTopology_01
  rw [Set.mem_powerset_iff]
  exact Set.subset_univ _

example {R : Type u} [SetModel R] [SetModel (Set R)] [OrderedField R] :
    IsOpen (SampleTopology_01 : Collection R) (Set.Ioo (0 : R) 1 ∪ Set.Ioo 2 3) := by
  unfold IsOpen
  unfold SampleTopology_01
  rw [Set.mem_powerset_iff]
  exact Set.subset_univ _

end Aim
