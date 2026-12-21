/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Collection
import Aim.Algebra.Structures.Field

/-!
# Topologies

A topology on a set: a collection of subsets satisfying the open-set axioms.
This file defines `IsTopology`, the open-set axioms for a collection.

Topological spaces, which specify a topology on their set of points, belong
to `Aim/Topology/TopologicalSpaces`.
-/

namespace Aim

universe u

/-- `T` is a topology on `X`. -/
structure IsTopology {X : Type u} [SetModel X] [SetModel (Set X)] (T : Collection X) : Prop where
  empty_mem : ∅ ∈ T
  univ_mem : Set.univ ∈ T
  sUnion_mem : ∀ C : Collection X, C ⊆ T → ⋃₀ C ∈ T
  inter_mem : ∀ U V : Set X, U ∈ T → V ∈ T → U ∩ V ∈ T -- This needs to be set to the finite intersection

def IndiscreteTopology {X : Type u} [SetModel X] [SetModel (Set X)] : Collection X :=
  { U : Set X | U = ∅ ∨ U = Set.univ }

abbrev TrivialTopology {X : Type u} [SetModel X] [SetModel (Set X)] : Collection X :=
  IndiscreteTopology

def IsOpen {X : Type u} [SetModel X] [SetModel (Set X)] (T : Collection X) (S : Set X) : Prop :=
  S ∈ T


-- OpenSet : Complete
-- Discrete topology
-- Indiscrete Topology
-- trivial topology
-- finite complement topology
-- coarser
-- finer
-- strictly coarser
-- strictly finer
-- comparable
-- larger
-- smaller


end Aim
