/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.Preorder
import Aim.OrderTheory.Bounds.Bounds

/-!
# Directed sets

Placeholder for the definitions of directed sets. This file has no
declarations yet. What goes here is to be written in by the user.

The folder was added on 1 January 2027 at the user's word (ORD-009 in the
root `TODO.md`; notes Q685 to Q687).

A directed set is a preordered set in which every two elements have an upper
bound. Two sources were read:

* Bourbaki, *Theory of Sets*, III, §1, no. 10, Definition 7, p. 145: a
  preordered set is right directed if every subset of two elements is
  bounded above, and left directed if every such subset is bounded below.
* Kelley, *General Topology*, chapter 2: the relation is transitive and
  reflexive, and every two members have a common follower.

Beardon, *Limits: A New Approach to Real Analysis*, is the book the user
reads for this. It is not in the library index and was not read. Check
whether it asks the relation to be reflexive before choosing the class the
definition sits on.

What the first declaration will need, both imported above:

* a preorder: `Preorder`, in `Aim/OrderTheory/Orders/Preorder.lean`;
* an upper bound of a set: `IsUpperBound`, in
  `Aim/OrderTheory/Bounds/Bounds.lean`.

Open, and not decided here: where nets and the words "eventually" and
"frequently" go (notes Q686).
-/

namespace Aim

universe u

end Aim
