import Aim.Relations.Interface.Relation
import Aim.Relations.Interface.FunctionGraph
import Aim.Relations.Theorems.Relation
import Aim.Relations.Theorems.FunctionGraph
import Aim.Relations.Equivalence.EquivalenceAggregator
import Aim.Relations.Product.ProductAggregator

/-!
# Relations Module Aggregator

Exports the type of relations (a relation is a set of ordered pairs); the
domain, the range and the converse of a relation, and the image and the
preimage of a set under a relation, with their lemmas; and
single-valued relations, total relations and relations total on a set.

Also exports two subfolders, each holding one placeholder file with no
declarations (added on 18 December 2026 at the user's word):

* `Equivalence/`: equivalence relations.
* `Product/`: the products, kept together; the Cartesian product of two
  sets first.

Congruence relations are not here: their placeholder is in
`Aim/Algebra/UniversalAlgebra/CongruenceRelations`.

The design, the planned files and the stage order are in
`architecture/relations-functions-maps.md`.
-/
