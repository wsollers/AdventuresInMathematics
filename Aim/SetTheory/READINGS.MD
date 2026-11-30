# Set Theory Reading Guide

## Readings

- Herbert B. Enderton — *Elements of Set Theory*.
- Paul R. Halmos — *Naive Set Theory*.

These are the chosen readings for this development. Record editions and exact
chapter, page, and theorem references as the material is studied.

The library currently uses typed sets (`Set X`), not a construction of an
untyped universe satisfying the axioms of set theory. Translate each reading
into that setting explicitly; do not assume every foundational construction
in the books is already represented here.

The layout of this folder, and how ZFC and NBG will later fit beside the
typed construction, is in
[architecture/set-interfaces.md](../../architecture/set-interfaces.md).

## Proof sequence

1. Finish the remaining overlap and disjointness lemmas in `Theorems/Predicates.lean`.
2. `Theorems/Subset.lean`: inclusion and extensional equality.
3. `Theorems/Algebra.lean`: binary operations, identities, absorption, distribution.
4. `Theorems/Complement.lean`: complements and set duality through double
   complement, De Morgan laws, and reversal of inclusion. Then
   `Theorems/Difference.lean`: the set difference `S \ T`, which builds on it.
5. `Theorems/Indexed.lean`: arbitrary unions and intersections, their inclusion
   rules, empty index cases, distribution, and indexed De Morgan laws. Its
   membership lemma `mem_sInter_iff` is in `Theorems/Membership.lean`. The
   file ends with the union of two collections (Enderton, chapter 2,
   exercises 21 and 22, p. 32) and with families that have two indices.
6. `Theorems/IndexSets.lean`: unions and intersections over a set of indices,
   `⋃ i ∈ J, F i` and `⋂ i ∈ J, F i`, where the index may itself be a set.
   Inclusion rules, the effect of changing the set of indices, distribution,
   and De Morgan's laws, then the same laws for a collection. Its membership
   lemmas `mem_biUnion_iff` and `mem_biInter_iff` are in
   `Theorems/Membership.lean`. Enderton, chapter 2, distributive laws and
   De Morgan's laws for a collection (pp. 30–31); Halmos, section 5 (p. 20).
7. `Theorems/SymmetricDifference.lean`: the symmetric difference `S ∆ T`, its
   two descriptions, and the laws that make it a sum with `∩` as product.
   Its membership lemma `mem_symmDiff_iff` is in `Theorems/Membership.lean`.
   Enderton, chapter 2, exercise 15 (p. 32); Halmos, section 5 (p. 18). Both
   write it `A + B`.
8. `Theorems/Powerset.lean`: the power set `𝒫 S`, its behaviour under
   inclusion, intersection, union and difference, and its union and
   intersection as a collection. Enderton, chapter 2, exercises 6, 7 and 10
   (p. 26) and 19 (p. 32); Halmos, section 5 (pp. 19–20).

Steps 6, 7 and 8 do not depend on one another: step 7 needs only step 4, and
steps 6 and 8 need step 5. They can be taken in any order.

New statements are learner proof stubs. Some complement results need classical
reasoning. No general theorem about syntactic dualization is claimed yet.

## Following this foundation

Develop general relations and functions in sibling `Aim/Relations` and
`Aim/Functions` folders when their first interfaces are introduced. Include
composition and identity laws, then function images and preimages and their
set laws. Keep general order duality in OrderTheory. This supports the later
algebraic hierarchy and number-system constructions without requiring a lattice
interface today.
