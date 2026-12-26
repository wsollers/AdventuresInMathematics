# Set Theory Reading Guide

## Readings

- Herbert B. Enderton — *Elements of Set Theory*.
- Paul R. Halmos — *Naive Set Theory*.
- Thomas Jech — *Set Theory*, 3rd edition. Chapter 1, "Axioms of set
  theory", pp. 6–11: the axioms and, from them, the pair, the ordered pair,
  union, power set, product, relation and function, each in a sentence. Use
  it as the checklist against Enderton.
- Patrick Suppes — *Axiomatic Set Theory* (Van Nostrand, 1960; Dover
  reprint, 1972). Zermelo–Fraenkel set theory from the axioms, each
  definition written formally. Chapter 2, "General developments", for the
  axioms, the set operations, ordered pairs and the product; chapter 3,
  "Relations and functions". The book is not in the library: the chapter
  titles are from memory and no page was read (**verify**). The entry in
  the relations guide has the sections.
- Solomon Feferman — *The Number Systems: Foundations of Algebra and
  Analysis*. Chapter 2, "The set-theoretical background": §2.2 for extended
  unions and intersections, (2:2-12), p. 34; §2.3 for pairs, products,
  relations and functions, pp. 36–53.

**Basis since 17 December 2026: Enderton.** The user's decision. Study goes
forward through his chapters in order, and the other books are read beside
him. His chapters against the files, from his table of contents:

| Enderton | Pages | Files here |
|---|---|---|
| 1, Introduction: extensionality, the empty set, pairs, union, intersection, subset, the set of all `x` such that | 1–6 | `Constructions/TypedSet/TypedSet.lean`, `Set.lean` |
| 2, Axioms | 17–22 | `Set.lean`, `Theorems/Membership.lean`, `Theorems/Pair.lean`, `Theorems/Powerset.lean` |
| 2, Arbitrary Unions and Intersections | 23–26 | `Theorems/Membership.lean` (`mem_sUnion_iff`, `mem_sInter_iff`), `Theorems/Indexed.lean` |
| 2, Algebra of Sets | 27–32 | `Theorems/Subset.lean`, `Algebra.lean`, `Complement.lean`, `Difference.lean`, `SymmetricDifference.lean`, `IndexSets.lean` |
| 3, Relations and Functions, ending with Ordering Relations | 35–64 | `Aim/Relations/`, `Aim/Relations/Functions/`, `Aim/OrderTheory/` |
| 4, Inductive Sets | 67–69 | `Aim/Induction/` |
| 4, Peano's Postulates | 70–72 | `Aim/PeanoSystem/` (`IsPeanoSystem`) |
| 4, Recursion on ω | 73–78 | `Aim/PeanoSystem/Theorems/Recursion.lean` |

Read in full on that day: pp. 2, 17, 68 and 70. The other page ranges are
from the table of contents.

These are the chosen readings for this development. Record editions and exact
chapter, page, and theorem references as the material is studied.

Pairs, the product of two sets, relations, functions and the calculus of
relations have their own guide, with Tarski and Givant added:
[Aim/Relations/READINGS.MD](../Relations/READINGS.MD).

The library currently uses typed sets (`Set X`), not a construction of an
untyped universe satisfying the axioms of set theory. Translate each reading
into that setting explicitly; do not assume every foundational construction
in the books is already represented here.

The layout of this folder, and how ZFC, NBG and TG fit beside the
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

9. `Theorems/Pair.lean`: the pair `{a, b}`. Feferman, Exercise Group 2.3,
   exercise 1(a) (p. 53). Then the two constructions of the ordered pair:
   `Constructions/LeanPair/LeanPair.lean`, the law of `(a, b)` (Feferman,
   (2:3-5), p. 37), and `Constructions/KuratowskiPair/KuratowskiPair.lean`,
   the pair `{ {a}, {a, b} }` (Feferman, exercise 1(b), p. 53; Enderton,
   chapter 3, the definition and Theorem 3A, p. 36; Jech, chapter 1, (1.1)
   and Exercise 1.1, p. 7).
10. `Theorems/Product.lean`: the product of two sets `A ×ˢ B`. Feferman,
    (2:3-8) and (2:3-14) (pp. 38 and 40); Enderton, chapter 3 (p. 37); Jech,
    chapter 1, (1.6) (p. 10).

Steps 6, 7 and 8 do not depend on one another: step 7 needs only step 4, and
steps 6 and 8 need step 5. They can be taken in any order. Steps 9 and 10
need only `Theorems/Membership.lean` and step 2, and do not depend on one
another.

New statements are learner proof stubs. Some complement results need classical
reasoning. No general theorem about syntactic dualization is claimed yet.

## Following this foundation

`Aim/Relations` was started on 1 December 2026; its reading guide is
[Aim/Relations/READINGS.MD](../Relations/READINGS.MD). `Aim/Relations/Functions` does
not exist yet.

Develop general relations and functions in sibling `Aim/Relations` and
`Aim/Relations/Functions` folders when their first interfaces are introduced. Include
composition and identity laws, then function images and preimages and their
set laws. Keep general order duality in OrderTheory. This supports the later
algebraic hierarchy and number-system constructions without requiring a lattice
interface today.
