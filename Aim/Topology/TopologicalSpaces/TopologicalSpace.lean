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
import Aim.Algebra.Theorems.OrderedField.Multiplication.Signs
import Aim.Algebra.Theorems.OrderedField.Subtraction.Subtraction
/-!
# Topological Spaces

Spaces equipped with a topology: open and closed sets, the usual topology
of the line, and the definitions of a neighborhood of a point and of the
interior, exterior, closure and boundary of a set. The definitions are here
because the theorems about balls in
`Aim/MetricSpaces/Spaces/MetricBalls.lean` are stated with them.
No theorem about them is stated here (cleared on 10 December 2026 at the
user's word).

A topology is a collection of subsets and needs no distance. Metric spaces
are in `Aim/MetricSpaces`; the theorem that the open sets of a metric space
form a topology joins the two.
-/

namespace Aim

universe u

/-- A topological space: a set `X` for which a topology has been specified. -/
class TopologicalSpace (X : Type u) [SetModel X] [SetModel (Set X)] where
  opens : Collection X
  isTopology : IsTopology opens

/-- A subset `U` of `X` is open: it belongs to the topology. -/
def TopologicalSpace.IsOpen {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (U : Set X) : Prop :=
  U ∈ opens

/-- A set is closed when its complement is open. -/
def TopologicalSpace.IsClosed {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (S : Set X) : Prop :=
  TopologicalSpace.IsOpen Sᶜ

/-- The usual topology of the line: a set is open when each of its points
has an open interval around it inside the set.

It is a `def` and not an `instance`: the line gets its topology from its
metric space, `MetricSpaces.RealLine`, which uses this definition.

`@[reducible]` tells Lean that the name is an abbreviation it may always
look inside. Lean asks for it on a definition whose type is a class,
because when Lean looks up a class by itself it does not look inside an
ordinary `def`. -/
@[reducible] def TopologicalSpaces.RealLine {R : Type u} [SetModel R] [SetModel (Set R)] [OrderedField R] : TopologicalSpace R where
  opens := { U : Set R | ∀ x, x ∈ U →
    ∃ a b : R, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U }
  isTopology := by
    constructor
    case empty_mem =>
      rw [Set.mem_setOf_iff]
      intro x hx
      exact False.elim (Set.notMem_empty hx)
    case univ_mem =>
      rw [Set.mem_setOf_iff]
      intro x hx
      refine ⟨x - 1, x + 1, ?_, ?_ ⟩
      . -- x lies strictly between x - 1 and x + 1
          unfold StrictlyBetween
          constructor
          . -- x - 1 < x
            rw [sub_lt_iff_lt_add]
            exact lt_add_one x
          . -- x < x + 1
            exact lt_add_one x
      . -- the interval is inside univ
        exact Set.subset_univ _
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


/-- `S` is a neighborhood of `x`: `S` contains an open set that contains `x`.
`S` itself need not be open.

  IsNeighborhood S x  :⟺  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S

Sutherland, Definition 9.22, p. 94. He notes that some writers require a
neighborhood to be open; this is the more common definition, and Mathlib's
(`mem_nhds_iff`). The interior of `S`, below, is the set of points of which
`S` is a neighborhood. -/
def TopologicalSpace.IsNeighborhood {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X]
    (S : Set X) (x : X) : Prop :=
  ∃ U : Set X, TopologicalSpace.IsOpen U ∧ x ∈ U ∧ U ⊆ S

/-- Points contained in an open subset of `S`. -/
def TopologicalSpace.interior {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (S : Set X) : Set X :=
  {x : X | ∃ U : Set X, TopologicalSpace.IsOpen U ∧ x ∈ U ∧ U ⊆ S}

/-- The interior of the complement. -/
def TopologicalSpace.exterior {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (S : Set X) : Set X :=
  TopologicalSpace.interior Sᶜ

/-- Points whose every open neighborhood meets `S`. -/
def TopologicalSpace.closure {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (S : Set X) : Set X :=
  {x : X | ∀ U : Set X, TopologicalSpace.IsOpen U → x ∈ U → (U ∩ S).Nonempty}

/-- Points in the closures of both the set and its complement. -/
def TopologicalSpace.boundary {X : Type u} [SetModel X] [SetModel (Set X)] [TopologicalSpace X] (S : Set X) : Set X :=
  TopologicalSpace.closure S ∩ TopologicalSpace.closure Sᶜ

end Aim
