# Parked

Lean files that are kept and are not part of the library. `lake build` does
not build them, nothing under `Aim/` imports them, and the conventions
check and the proof counts do not read them. To check that they still
compile:

    lake build Parked

A parked file may import `Aim`. `Aim` never imports a parked file.

## Algebra study drafts

The active starting point is `BareSet`, `PointedSet`, the empty
`Magma` namespace and `Aim/Algebra/Operations`, which since 26 December 2026
holds laws of composition and translations written afresh. Use these patches as reading copies, one topic at a
time. The [design outline](../architecture/algebra-redesign-outline.txt)
records the broader plan.

1. [LawOfComposition.patch](LawOfComposition.patch) contains the graph
   correspondence, the two natural-number certificates and their tests.
2. [FunctionsTranslationsConverse.patch](FunctionsTranslationsConverse.patch)
   follows the first snapshot. It contains the function interface, both
   representations, translations, inverse predicates and converse exercises.

The patches include historical backlog changes. Review the relevant hunk
when revisiting a topic. The older `RelationsFunctionsMaps.patch` is an
independent draft with overlapping definitions.

## FormalConceptAnalysis

Parked on 16 December 2026 at the user's word ("Park them"), after the
review in note Q464. The files came in on the same day, from another
session, in commit `0cf16ce`. They cover Ganter and Wille, chapter 0 and
chapter 1 through section 1.2. The contents are unchanged apart from the
`import` lines.

| File | Was | Holds |
|---|---|---|
| `CompleteLattice.lean` | `Aim/OrderTheory/Lattices/CompleteLattice.lean` | complete lattice, neighbours, embeddings, irreducibles, density, distributivity |
| `GaloisConnection.lean` | `Aim/OrderTheory/GaloisConnection.lean` | antitone Galois connection, closure operator, common neighbours of a relation |
| `FormalConceptAnalysis.lean` | `Aim/FormalConceptAnalysis/FormalConceptAnalysis.lean` | formal context, derivations, formal concept, the concept lattice |
| `ContextReduction.lean` | `Aim/FormalConceptAnalysis/ContextReduction.lean` | clarified and reduced contexts, arrows, double foundedness |
| `SourceCoverage.md` | `Aim/FormalConceptAnalysis/SourceCoverage.md` | the audit against the book |

The two aggregators (`LatticesAggregator.lean`,
`FormalConceptAnalysisAggregator.lean`) held imports only and were deleted.

The plan (FCA-001 in the root `TODO.md`): a definition comes back under
`Aim/` one section at a time, as the section is read, written to the
project's rules. What the parked code does not meet is listed in note Q464:
each theorem writes its own type binders; a docstring with the English
statement and the formal line; one statement per lemma; no `sorry` inside a
definition or an instance; names without Greek letters or abbreviations,
looked up in Mathlib; tactic-mode proofs; a test.
