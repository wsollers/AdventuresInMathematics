/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.PartialOrder
import Aim.OrderTheory.Bounds.Bounds

/-!
# Lattices

Placeholder for the definitions of lattices. This file has no declarations
yet. What goes here is to be written in by the user.

The folder was added on 1 January 2027 at the user's word. Its place and its
scope are LAT-001 in the root `TODO.md`.

A lattice is an ordered set in which every two elements have a least upper
bound and a greatest lower bound. Bourbaki, *Theory of Sets*, III, §1,
no. 11, Definition 8, p. 145.

What the first declaration will need, both imported above:

* a partial order: `PartialOrder`, in `Aim/OrderTheory/Orders/PartialOrder.lean`;
* least upper and greatest lower bounds of a set: `IsLUB` and `IsGLB`, in
  `Aim/OrderTheory/Bounds/Bounds.lean`.

Recorded in LAT-001 and not yet written: the form with two operations and
the absorption laws is a theorem, not a second definition.

A complete lattice written earlier for formal concept analysis is parked in
`Parked/FormalConceptAnalysis/CompleteLattice.lean` (FCA-001). It is not
imported here.

Sources chosen in `Aim/OrderTheory/READINGS.MD`: Davey and Priestley,
*Introduction to Lattices and Order*, then Grätzer, *Lattice Theory*. No
lattice chapter of either is page-checked.
-/

namespace Aim

universe u

end Aim
