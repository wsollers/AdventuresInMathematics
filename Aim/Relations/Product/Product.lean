/-!
# Products

Placeholder for products in the relations package. This file has no
declarations and no imports yet. What goes here is to be written in by the
user.

The folder holds, initially, the Cartesian product of two sets (decided by
the user on 18 December 2026).

The Cartesian product is already defined: `Set.prod A B`, written `A ×ˢ B`,
in `Aim/SetTheory/Product.lean`, with `mem_prod_iff` and `prod_mono` in
`Aim/SetTheory/Theorems/Product.lean`. `Aim/Relations/Interface/Relation.lean`
imports that definition, since a relation between elements of `A` and
elements of `B` is a subset of `A ×ˢ B`. Nothing was moved when this folder
was made. Not decided: whether the definition and its two lemmas move here,
or stay under `Aim/SetTheory` with this folder holding what is stated about
the product next.

Reading, from `Aim/Relations/READINGS.MD`: Enderton, *Elements of Set
Theory*, chapter 3, p. 37, the Cartesian product `A × B` and Lemma 3B;
Feferman, *The Number Systems*, §2.3, (2:3-8) and (2:3-9), p. 38, and
(2:3-14), p. 40; Jech, *Set Theory*, 3rd edition, (1.6), p. 10.

Not assigned to this folder: the product of an indexed family, designed in
`architecture/relations-functions-maps.md` under "Products"; and the
relative product of two relations (Suppes, *Axiomatic Set Theory*,
Definition 7, p. 63; Tarski, *Introduction to Logic*, §28, p. 86), which is
composition and is planned as `Q.comp R`.
-/

namespace Aim

end Aim
