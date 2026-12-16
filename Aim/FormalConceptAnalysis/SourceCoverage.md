# Ganter and Wille through §1.2

Source: Bernhard Ganter and Rudolf Wille, *Formal Concept Analysis: Mathematical Foundations*, Springer, 1999. Page references below are printed page numbers. Section 1.3 begins on p. 36. The source in the library is [the Ganter and Wille PDF](<D:/Readings/Sources/Foundations/Lattice and Order Theory/Formal Concept Analysis/Formal Concept Analysis Mathematical Foundations - Ganter.pdf>).

| Source | Lean coverage |
| --- | --- |
| §0.1, Definitions 1–9, pp. 1–5 | Project relations and converse, partial order, neighbours, comparability, chains and antichains, intervals, principal ideals and filters, embeddings, order isomorphism, indexed product and disjoint-sum comparisons, dual order, and bounds. Numerical width and length in Definition 4 await cardinal comparison and counting under CARD-001. |
| §0.2, Definitions 10–13, Propositions 1–2, pp. 5–7 | Pairwise and arbitrary bounds, completeness from arbitrary meets, join- and meet-irreducibility, density, the finite neighbour criterion, complete sublattices and maps preserving joins and meets. |
| §0.3, Definitions 14–15, Theorem 1 and Proposition 3, pp. 8–10 | The project's closure system, generated closure and fixed-point theorems give Theorem 1. The order interfaces state the two bounds on closed sets, the principal-ideal representation and the distributive and modular laws. |
| §0.4, Definitions 16–17, Propositions 4–9 and Theorem 2, pp. 11–14 | Antitone adjunction and its equivalent axioms, both triple composites, existence and uniqueness of a dual adjoint, closures, relation–powerset correspondence, and the covariant adjoint formulas. |
| §1.1, Definitions 18–21 and Propositions 10–11, pp. 17–19 | Context, both derivations, concept and order, rectangle criterion, relative powerset adjunction, closed extents and intents, and arbitrary unions on both sides. |
| §1.1, Theorem 3 and Definition 22, pp. 20–23 | Arbitrary meet and join, both intersection coordinates, representation by dense labels in both directions, the order context, transposition, canonical labels and incidence. |
| §1.2, Definitions 23–24 and Proposition 12, pp. 23–27 | Reconstruction of incidence, clarification, reduction of rows and columns, and the standard context of irreducibles. Uniqueness uses independent bijections on the object and attribute sets preserving and reflecting incidence. |
| §1.2, Definitions 25–26 and Propositions 13–15, pp. 31–33 | Down, up and double arrows, irreducibility, double foundedness for contexts and lattices, the finite and ascending-chain criteria, density and the standard-context extension. |
| §1.2, closing discussion, pp. 33–35 | Supremum and infimum foundedness, and the finitary closure conditions for algebraicity and its dual. Figure 1.11 and the worked cross tables and line diagrams are illustrations and are not independently formalized. |

## Reading the Lean statements

The sets `G` and `M` can be proper subsets of their ambient Lean types. An empty intersection of attribute sets in the book is therefore `K.M`; the ambient empty intersection is `Set.univ`. Proposition 11 intersects with the appropriate carrier. The empty meet and join in Theorem 3 use the same convention.

Definition 25 uses *strict* inclusion in the maximality tests. Definition 26 uses *non-strict* inclusion when extending a nonincident pair. Proposition 15 has a direction for a general context and a converse for the specific order context. An arbitrary doubly founded context need not have a doubly founded concept lattice.

The named statements are learner exercises wherever their bodies contain `sorry`. A successful build checks the declarations and their dependencies. Proof completion is tracked separately.

## Modules

- [Lattice definitions and bounds](../OrderTheory/Lattices/CompleteLattice.lean)
- [Galois connections](../OrderTheory/GaloisConnection.lean)
- [Closure systems](../OrderTheory/ClosureSystem.lean)
- [Formal concepts and representation](FormalConceptAnalysis.lean)
- [Context reduction and arrows](ContextReduction.lean)
