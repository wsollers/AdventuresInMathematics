/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.SetTheory.Set
import Aim.SetTheory.Collection

/-!
# Filters

Placeholder for the definition of a filter and for the words "eventually"
and "frequently". This file has no declarations yet. What goes here is to be
written in by the user.

The folder was added on 1 January 2027 at the user's word (TOPO-002 in the
root `TODO.md`; notes Q686 and Q687). His decision that day: the terms are
defined as Mathlib defines them, each when the work first meets it.

Mathlib's definitions, read in the copy under `validation/mathlib`:

* `Filter α`, in `Mathlib/Order/Filter/Defs.lean`: a structure that holds a
  collection `sets` of subsets of `α` and three facts. The whole type is in
  `sets`. A set that contains a member of `sets` is in `sets`. The
  intersection of two members of `sets` is in `sets`.
* `Filter.Eventually p f`, same file: the set of `x` with `p x` is a member
  of `f`.
* `Filter.Frequently p f`, same file: not (eventually not `p`).
* `Filter.atTop`, in `Mathlib/Order/Filter/AtTopBot/Defs.lean`, for a
  preorder; `Filter.cofinite`, in `Mathlib/Order/Filter/Cofinite.lean`;
  `MeasureTheory.ae`, in `Mathlib/MeasureTheory/OuterMeasure/AE.lean`.

Imports. The definition of a filter needs sets and collections only, and
both are imported above. Keep this file free of imports from the rest of
`Aim/Topology`, and from analysis and measure theory. Then order theory,
analysis and measure theory can each import this file without importing
topology, and no cycle of imports can form. A consumer imports this file,
never `TopologyAggregator`.

A filter that needs more than sets is defined in the subject that supplies
what it needs: the tails of a directed set in
`Aim/OrderTheory/DirectedSets`, the neighbourhoods of a point in topology,
the sets with a null complement in measure theory.
-/

namespace Aim

universe u

end Aim
