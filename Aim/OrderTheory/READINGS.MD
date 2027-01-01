# Order Theory Reading Guide

## Reading sequence

1. Davey and Priestley — *Introduction to Lattices and Order*.
2. Grätzer — *Lattice Theory*.
3. Schröder — *Ordered Sets*.

These are the chosen sources for the order-theory development. Editions and
chapter, page, and theorem references will be recorded when the corresponding
material is studied; none are assigned here yet.

## Current scope

Start with preorders and partial orders, alongside the existing total-order
development. Lattice interfaces are not written yet; their place is the
subfolder `Lattices/` of this folder, added on 1 January 2027 with
placeholder files (LAT-001 in the root `TODO.md`). Directed sets have the
subfolder `DirectedSets/`, added the same day (ORD-009). Bounds and completeness
proofs can be revisited as they arise in the later real-number constructions.

## References recorded so far

Davey and Priestley, *Introduction to Lattices and Order*, chapter 1:

| Section | Page | Content | File |
| --- | --- | --- | --- |
| 1.2 | 2 | non-comparability, written `x ∥ y` | `Comparability.lean` |
| 1.3 | 3 | chains and antichains; a subset of either is one | `Chains.lean` |
| 1.23 | 16 | maximal and minimal elements, and how they differ from greatest and least | `Bounds.lean`, `Chains.lean` |
| 1.34 (i) | not recorded (PDF page 18 of the library copy) | order-preserving (monotone) maps; the book does not name antitone maps | `Monotone.lean` |

## Proof sequence for chains

1. `Comparability.lean`: the two definitions by name, then comparable
   elements, incomparable elements, and totality.
2. `Bounds.lean`, section 11: a greatest element is maximal.
3. `Chains.lean`: chains, antichains, sets that are both, total orders, and
   the maximal elements of chains and antichains.

Waiting on other subjects: finite chains, width and height need finite sets
([cardinality design](../../architecture/cardinality.md)); Zorn's lemma and
the Hausdorff maximal principle need the axiom of choice. Well-ordered sets
and transfinite induction are placed in this folder, in `WellOrder.lean`,
and are not written (ORD-001 in the root `TODO.md`).

Keep source-specific definitions and conventions explicit when translating
statements into the project-owned Lean interfaces. Preserve proof stubs for
the learner unless a proof is requested.
