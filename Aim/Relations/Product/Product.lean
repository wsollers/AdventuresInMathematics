/-!
# Products

The symmetry of a product acts on individual pairs. It induces the
inverse of a graph. The Cartesian product of sets `A ×ˢ B` is defined
in `Aim/SetTheory/Product.lean`.

Reading, from `Aim/Relations/READINGS.MD`: Enderton, *Elements of Set
Theory*, chapter 3, p. 37, the Cartesian product `A × B` and Lemma 3B;
Feferman, *The Number Systems*, §2.3, (2:3-8) and (2:3-9), p. 38, and
(2:3-14), p. 40; Jech, *Set Theory*, 3rd edition, (1.6), p. 10.

The remaining products are listed under "Products" in
`architecture/relations-functions-maps.md` (PROD-001 in `TODO.md`).
The relative product of two relations (Suppes, *Axiomatic Set Theory*,
Definition 7, p. 63; Tarski, *Introduction to Logic*, §28, p. 86) is
composition, defined as `Graph.comp` in `Aim/Relations/Graph/Interface/Graph.lean`.
-/

namespace Aim

universe u v

/-- The symmetry of the product sends `(x, y)` to `(y, x)`. On the real
plane this is reflection across the diagonal `y = x`. -/
abbrev productSymmetry {X : Type u} {Y : Type v} : X × Y → Y × X :=
    Prod.swap

end Aim
