# AdventuresInMathematics (`aim`)

A self-contained Lean 4 library for undergraduate mathematics, built from the ground up without `mathlib4`.

## Ignorance map

Where the study is headed: simulating pursuit and evasion, with noise, on a surface that deforms in time. The map shows the subjects between the Lean foundations and that target, as they stood on 11 December 2026.

[![Ignorance map: the subjects between the Lean foundations and simulating pursuit on a deforming surface](architecture/ignorance-map.png)](architecture/ignorance-map.png)

- The pen line is the Lean frontier: the work so far is left of it.
- 𝕄∀ marks a subject whose core Mathlib covers, and 𝕄∃ one where Mathlib has some of it, checked against the Mathlib source of 23 July 2026. The marks record what exists there; the project still builds its own.
- Arrows show the main way into a subject, not every dependency.

## Foundations flashcards

The ordered-fields Foundations deck has 375 public cards across nine stages, with theorem statements, prerequisite and hypothesis questions, and proof reconstruction.

- [Study the interactive web deck](https://wsollers.dev/AdventuresInMath/flashcards/) (mobile/tablet and desktop)
- [Review the version-controlled cards](flashcards/content/ordered-fields/)
- [Web app implementation and local-progress details](flashcards/web/README.md)

Review progress and unlocked levels are stored only in the browser, never in this public repository. The mathematical statements in the deck are not claims of formal Lean verification; see the coverage report for outstanding `sorry` placeholders.


## Architecture & Dependency Spine

The modules are listed in the order `Aim.lean` imports them. They are not one linear progression: logic, sets, the number systems and analysis can each be started on their own, and analysis depends on the interfaces for sets, natural numbers and complete ordered fields, never on a particular construction.

1. **Common** (`namespace Aim.Common`)
   - [`Aim/Common/Common.lean`](Aim/Common/Common.lean) — Project-wide foundations, universe conventions, and the `lemma`, `proposition`, `corollary` and `exercise` keywords.
   - [`Aim/Common/Tactics.lean`](Aim/Common/Tactics.lean) — `nth_rewrite`, `nth_rw` and `push_neg` (with its `@[push]` attribute) adapted from Mathlib with attribution and the [Apache-2.0 license](Aim/Common/LICENSE). Imported by `Common`; requires only Lean, not Mathlib.
   - [`Aim/Common/AimTactic.lean`](Aim/Common/AimTactic.lean) — The project's own tactics: `contrapositive` (goal or `at h`), the arithmetic tactics (`aim_sub_order`, `aim_order`, `aim_algebra`, the single steps such as `add_both_sides` and `cancel_add`) and `help?`, which suggests a step. They use lemmas tagged in the `Rules.lean` files, including [addition rules](Aim/Algebra/Arithmetic/Addition/Rules.lean).
   - [`Aim/Common/DeMorgan.lean`](Aim/Common/DeMorgan.lean) — Use `by DeMorgan` for De Morgan identities, `DeMorgan at h` for a hypothesis, or `DeMorgan at *` for both the context and goal. `DeMorgan -classical` uses only constructive rules. Add theorem names to [DeMorganRules.lean](Aim/Common/DeMorganRules.lean). The tactic looks them up in the current proof environment. Import [IndexSets](Aim/SetTheory/Theorems/IndexSets.lean) for all [set examples](tests/DeMorgan.lean). Missing nonemptiness assumptions become goals.
   - [`Aim/Common/conventions.json`](Aim/Common/conventions.json) and [`Aim/Common/Notation.tex`](Aim/Common/Notation.tex) — Notation, naming and conventions; see [Notation and conventions](#notation-and-conventions).
2. **Identity and Equality** (class `Aim.Identity`; the mathematics-facing development, with Lean's `=` as the identity everything uses)
   - [`Aim/IdentityAndEquality/Interface/Identity.lean`](Aim/IdentityAndEquality/Interface/Identity.lean) — Identity characterized by Leibniz's law.
   - [`Aim/IdentityAndEquality/Interface/NumericalQuantifiers.lean`](Aim/IdentityAndEquality/Interface/NumericalQuantifiers.lean) — Tarski's finite numerical quantifiers.
   - [`Aim/IdentityAndEquality/Theorems/Identity.lean`](Aim/IdentityAndEquality/Theorems/Identity.lean) — Reflexivity, symmetry, transitivity and the other laws derived from Leibniz's law.
   - [`Aim/IdentityAndEquality/Theorems/NumericalQuantifiers.lean`](Aim/IdentityAndEquality/Theorems/NumericalQuantifiers.lean) — Relations among the numerical quantifiers.
   - [`Aim/IdentityAndEquality/Constructions/`](Aim/IdentityAndEquality/Constructions/) — Three constructions, each with its `Satisfies` certificate: [`LeanEquality`](Aim/IdentityAndEquality/Constructions/LeanEquality/LeanEquality.lean) (Lean's `=` itself), [`InductiveEquality`](Aim/IdentityAndEquality/Constructions/InductiveEquality/InductiveEquality.lean) (`InductiveEq`), [`LeibnizEquality`](Aim/IdentityAndEquality/Constructions/LeibnizEquality/LeibnizEquality.lean) (`LeibnizEq`).
   - [`Aim/IdentityAndEquality/IdentityAndEqualityAggregator.lean`](Aim/IdentityAndEquality/IdentityAndEqualityAggregator.lean) — Aggregator.
   - Design: [`architecture/identity-and-equality.md`](architecture/identity-and-equality.md).
3. **Metalanguage** (types `Aim.MetaSet`, `Aim.MetaTuple`, `Aim.MetaList`, `Aim.MetaMultiset`, `Aim.MetaTree`, `Aim.MetaNat`)
   - [`Aim/MetaLanguage/MetaLanguageAggregator.lean`](Aim/MetaLanguage/MetaLanguageAggregator.lean) — The metalanguage of mathematics: the data structures used to build logic, imported only by the logic layers. Aggregator; its docstring lists the contents and the import rule.
   - [`Aim/MetaLanguage/Set.lean`](Aim/MetaLanguage/Set.lean) — `MetaSet`, the set logic uses. Today the typed set `Aim.Set` under a second name, with the trigger for giving it a type of its own.
   - [`Aim/MetaLanguage/Collections/`](Aim/MetaLanguage/Collections/) — [`Tuple`](Aim/MetaLanguage/Collections/Tuple.lean) (`Fin k → X`), [`List`](Aim/MetaLanguage/Collections/List.lean) (Lean's `List`), [`Multiset`](Aim/MetaLanguage/Collections/Multiset.lean) (lists up to permutation), [`Tree`](Aim/MetaLanguage/Collections/Tree.lean).
   - [`Aim/MetaLanguage/Algorithms/Text.lean`](Aim/MetaLanguage/Algorithms/Text.lean) — Text algorithms on strings of symbols. Written: `MetaList.cutPrefix?` (cut a text off the front of another) and `MetaList.substitute` (put a text in place of each occurrence of a symbol), with seven learner stubs. Append, take, drop and split are Lean's. Replacing one text by another is not written.
   - [`Aim/MetaLanguage/Nat.lean`](Aim/MetaLanguage/Nat.lean) — `MetaNat`, a natural number written as a text of strokes (`MetaList Stroke`). `+` joins two texts, `*` substitutes a text for each stroke, `sub?` cuts a text off the front, `≤` is "begins". Seventeen learner stubs: zero and the successor, the four defining equations, commutativity of `+`, the order, and agreement with Lean's `Nat`. Checks in [`tests/MetaLanguage.lean`](tests/MetaLanguage.lean).
   - Identity in the metalanguage is Lean's `=`, used directly. Identity and Equality above is the mathematics-facing development and is not imported here.
4. **Logic** (`namespace Aim.Logic`)
   - [`Aim/Logic/Syntax.lean`](Aim/Logic/Syntax.lean) — Propositional variables (`A, B, C`), formula syntax trees, string parsing (`"A AND B"`).
   - [`Aim/Logic/Valuation.lean`](Aim/Logic/Valuation.lean) — Truth values, truth-functional valuations (`eval`), truth tables, and tautologies ($\models \varphi$).
   - [`Aim/Logic/Sentential.lean`](Aim/Logic/Sentential.lean) — Sentential (propositional) axioms and inference rules ($\vdash \varphi$).
   - [`Aim/Logic/Predicate.lean`](Aim/Logic/Predicate.lean) — Universal ($\forall$) and existential ($\exists, \exists!$) quantifiers.
   - [`Aim/Logic/Equality.lean`](Aim/Logic/Equality.lean) — Identity and Leibniz substitution axioms ($x = y \to P(x) \to P(y)$).
   - [`Aim/Logic/Choice.lean`](Aim/Logic/Choice.lean) — Axiom of Choice and definite description.
   - [`Aim/Logic/LogicAggregator.lean`](Aim/Logic/LogicAggregator.lean) — Aggregator.
   - [`Aim/Logic/READINGS.MD`](Aim/Logic/READINGS.MD) — Reading-first study guide (source-linked Enderton, Tarski, Buss, Mileti, and other Logic sources; exercises, notes, and mastery checkpoints).
   - [`Aim/Logic/logic-todo.md`](Aim/Logic/logic-todo.md) — Plan for the propositional, first-order, second-order, modal and temporal logics; their folders exist and are empty.
5. **Set Theory** (types `Aim.Set`, `Aim.Class`, `Aim.Collection`, `Aim.Family`)
   - [`Aim/SetTheory/SetInterface.lean`](Aim/SetTheory/SetInterface.lean) — The contract every construction of sets certifies: membership, extensionality, comprehension.
   - [`Aim/SetTheory/SetModel.lean`](Aim/SetTheory/SetModel.lean) — Selects a certified representation. See [set interfaces](architecture/set-interfaces.md) for the section-local ZFC switch.
   - [`Aim/SetTheory/Constructions/TypedSet/TypedSet.lean`](Aim/SetTheory/Constructions/TypedSet/TypedSet.lean) — The default predicate representation of `Aim.Set`. Its certificate is in [`Satisfies/SetInterface.lean`](Aim/SetTheory/Constructions/TypedSet/Satisfies/SetInterface.lean).
   - [`Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean`](Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean) — The ZFC development is in progress. Its bounded sets, power spaces and products are certified in [`Satisfies/SetInterface.lean`](Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean).
   - [`Aim/SetTheory/Constructions/NBGSet/NBGSet.lean`](Aim/SetTheory/Constructions/NBGSet/NBGSet.lean) — Scaffold for the von Neumann–Bernays–Gödel construction: the type of objects and membership, no axioms yet. Its certificate scaffold is in [`Satisfies/SetInterface.lean`](Aim/SetTheory/Constructions/NBGSet/Satisfies/SetInterface.lean).
   - [`Aim/SetTheory/Constructions/TGSet/TGSet.lean`](Aim/SetTheory/Constructions/TGSet/TGSet.lean) — Scaffold for the Tarski–Grothendieck construction: the type of sets and membership, no axioms yet. Its certificate scaffold is in [`Satisfies/SetInterface.lean`](Aim/SetTheory/Constructions/TGSet/Satisfies/SetInterface.lean).
   - [`Aim/SetTheory/Set.lean`](Aim/SetTheory/Set.lean) — The file other subjects import. $\subseteq, \cup, \cap, \setminus$, complement, indexed unions and intersections, each defined by set-builder, with their notation.
   - [`Aim/SetTheory/Predicates.lean`](Aim/SetTheory/Predicates.lean) — Nonemptiness, disjointness, overlap, and partial overlap without order assumptions. Learner lemmas are in [`Theorems/Predicates.lean`](Aim/SetTheory/Theorems/Predicates.lean).
   - [`Aim/SetTheory/Class.lean`](Aim/SetTheory/Class.lean) — Classes: the things satisfying a predicate. A class is a set in the typed construction; represented and proper classes over a foundational universe.
   - [`Aim/SetTheory/Collection.lean`](Aim/SetTheory/Collection.lean) — Unindexed collections of sets; a collection is a set of sets.
   - [`Aim/SetTheory/Family.lean`](Aim/SetTheory/Family.lean) — Indexed families of sets.
   - [`Aim/SetTheory/Cover.lean`](Aim/SetTheory/Cover.lean) — A collection covers a set when the set lies in the union of the collection, `C.Covers S`. Subcovers, open covers and covers by a family are stated with it. Learner lemmas are in [`Theorems/Cover.lean`](Aim/SetTheory/Theorems/Cover.lean); one of them speaks of elements.
   - [`Aim/SetTheory/Powerset.lean`](Aim/SetTheory/Powerset.lean) — The power set $\mathcal{P}(S)$, a collection. Learner lemmas are in [`Theorems/Powerset.lean`](Aim/SetTheory/Theorems/Powerset.lean).
   - [`Aim/SetTheory/Pair.lean`](Aim/SetTheory/Pair.lean) — The pair `{a, b}`, which has no order. Learner lemmas are in [`Theorems/Pair.lean`](Aim/SetTheory/Theorems/Pair.lean).
   - [`Aim/SetTheory/OrderedPairInterface.lean`](Aim/SetTheory/OrderedPairInterface.lean) — The contract of an ordered pair: one law, that two pairs are equal exactly when their terms are. Constructions include [`LeanPair`](Aim/SetTheory/Constructions/LeanPair/LeanPair.lean), Lean's `(a, b)`, which the project uses, and [`KuratowskiPair`](Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean), the collection `{ {a}, {a, b} }`. The [ZFC pair certificate](Aim/SetTheory/Constructions/ZFCSet/Satisfies/OrderedPairInterface.lean) verifies the encoding used by ZFC products.
   - [`Aim/SetTheory/Product.lean`](Aim/SetTheory/Product.lean) — The product of two sets, $A \times B$, written `A ×ˢ B`: the set of ordered pairs. Learner lemmas are in [`Theorems/Product.lean`](Aim/SetTheory/Theorems/Product.lean).
   - [`Aim/SetTheory/Theorems/IndexSets.lean`](Aim/SetTheory/Theorems/IndexSets.lean) — Unions and intersections over a set of indices, $\bigcup_{i \in J} F_i$ and $\bigcap_{i \in J} F_i$, defined in `Set.lean`; distribution and De Morgan's laws, also for a collection.
   - [`Aim/SetTheory/Theorems/SymmetricDifference.lean`](Aim/SetTheory/Theorems/SymmetricDifference.lean) — The symmetric difference $S \mathbin{\triangle} T$, defined in `Set.lean`, and its laws.
   - [`Aim/SetTheory/Theorems/Membership.lean`](Aim/SetTheory/Theorems/Membership.lean) — One membership lemma for each set operation; with extensionality and `mem_setOf_iff`, the contract for `Set`.
   - [`Aim/SetTheory/SetTheoryAggregator.lean`](Aim/SetTheory/SetTheoryAggregator.lean) — Aggregator.
   - Design: [`architecture/set-interfaces.md`](architecture/set-interfaces.md).
   - Planned, not started: finite sets, equinumerosity, counting and countable sets. Design and dependencies: [`architecture/cardinality.md`](architecture/cardinality.md).
6. **Relations** (type `Aim.Relation`)
   - [Graph](Aim/Relations/Graph/Interface/Graph.lean) — Sets of pairs, projections and inverse, with [proved theorems](Aim/Relations/Graph/Theorems/Graph/GraphAggregator.lean).
   - [Relation](Aim/Relations/Relation/Interface/Relation.lean) — Graphs viewed as binary relations, with [predicate conversion exercises](Aim/Relations/Relation/Theorems/Relation.lean).
   - [Functional graphs](Aim/Relations/Graph/Interface/FunctionGraph.lean) — Totality, single-valuedness, injectivity and surjectivity, with [theorem exercises](Aim/Relations/Graph/Theorems/FunctionGraph.lean).
   - [`Aim/Relations/Equivalence/Equivalence.lean`](Aim/Relations/Equivalence/Equivalence.lean) — The classes of a relation (the quotient set) and the canonical mapping. Learner theorem stubs.
   - [Product symmetry](Aim/Relations/Product/Product.lean) — The map sending `(x, y)` to `(y, x)` and its [laws](Aim/Relations/Product/Theorems/Product.lean).
   - [`Aim/Relations/RelationsAggregator.lean`](Aim/Relations/RelationsAggregator.lean) — Aggregator.
   - [`Aim/Relations/READINGS.MD`](Aim/Relations/READINGS.MD) — Reading guide: Feferman, Enderton, Jech, Suppes, Tarski and Givant, with page references and the points where they differ.
   - Design, planned files and stage order: [`architecture/relations-functions-maps.md`](architecture/relations-functions-maps.md).
7. **Functions and mappings** (under `Aim/Relations/`)
   - [`Aim/Relations/Functions/Interface/Function.lean`](Aim/Relations/Functions/Interface/Function.lean) — A function is Lean's `f : X → Y`; its graph is the set of pairs `(x, f x)`, a relation. The range of a function, the image of a set and the preimage of a set, each defined through the graph.
   - [`Aim/Relations/Functions/Theorems/Graph.lean`](Aim/Relations/Functions/Theorems/Graph.lean) — A relation is the graph of a function exactly when it is total and single-valued, and the function is unique. This is what "well defined" means. Learner theorem stubs.
   - [`Aim/Relations/Functions/Theorems/Image.lean`](Aim/Relations/Functions/Theorems/Image.lean) — Membership in the range, in an image and in a preimage of a function, in terms of `f x`. Learner theorem stubs.
   - [`Aim/Relations/Functions/FunctionsAggregator.lean`](Aim/Relations/Functions/FunctionsAggregator.lean) — Aggregator.
   - [Mapping interface](Aim/Relations/Mappings/Interface/Mapping.lean) and [mapping theorems](Aim/Relations/Mappings/Theorems/Mapping.lean) — Placeholders for the next stage of the [design](architecture/relations-functions-maps.md).
8. **Induction** (declarations directly in `namespace Aim`)
   - [`Aim/Induction/GeneratedSet.lean`](Aim/Induction/GeneratedSet.lean) — The set generated by a monotone operator on sets: the smallest set closed under it. Its induction principle, that it is closed, and inversion. All five theorems are proved. The iteration theorem for Peano systems is planned as its first instance.
   - [`Aim/Induction/InductionAggregator.lean`](Aim/Induction/InductionAggregator.lean) — Aggregator.
9. **Order Theory** (declarations directly in `namespace Aim`)
   - [`Aim/OrderTheory/OrderRelations.lean`](Aim/OrderTheory/OrderRelations.lean) — Individual comparison laws, optional decidability, and simple law wrappers.
   - [`Aim/OrderTheory/READINGS.MD`](Aim/OrderTheory/READINGS.MD) — Reading sequence: Davey and Priestley, then Grätzer, then Schröder.
   - [`Aim/OrderTheory/Orders/Preorder.lean`](Aim/OrderTheory/Orders/Preorder.lean) — Bundles reflexivity, transitivity, and linked strict comparison; derives strict and mixed comparison lemmas.
   - [`Aim/OrderTheory/Orders/PartialOrder.lean`](Aim/OrderTheory/Orders/PartialOrder.lean) — `PartialOrder` extends `Preorder` with antisymmetry and its comparison lemmas.
   - [`Aim/OrderTheory/Orders/TotalOrder.lean`](Aim/OrderTheory/Orders/TotalOrder.lean) — `TotalOrder` extends `PartialOrder` with totality; strict comparison is inherited and decidability is separate.
   - [`Aim/OrderTheory/Orders/Comparisons.lean`](Aim/OrderTheory/Orders/Comparisons.lean) — The order lemmas in one place: `Comparisons a b` (what `<`, `≤`, `=`, `≠`, `>`, `≥` say of each other, in a total order) and `ComparisonChains a b c` (how two comparisons join; strict wins, in a preorder). Each line has the name of its lemma.
   - [`Aim/OrderTheory/Comparability.lean`](Aim/OrderTheory/Comparability.lean) — Comparable and incomparable elements, `a ∥ b`; totality as comparability of every pair. Learner theorem stubs.
   - [`Aim/OrderTheory/MinMax.lean`](Aim/OrderTheory/MinMax.lean) — Maximum and minimum from decidable comparison.
   - [`Aim/OrderTheory/Between.lean`](Aim/OrderTheory/Between.lean) — Inclusive and strict betweenness.
   - [`Aim/OrderTheory/Bounds/Bounds.lean`](Aim/OrderTheory/Bounds/Bounds.lean) — Upper and lower bounds, boundedness, greatest and least elements, least upper and greatest lower bounds, maximal and minimal elements.
   - [`Aim/OrderTheory/Chains.lean`](Aim/OrderTheory/Chains.lean) — Chains and antichains as properties of a set; in a chain a maximal element is the greatest, and in an antichain every element is maximal. Learner theorem stubs.
   - [`Aim/OrderTheory/Inclusion.lean`](Aim/OrderTheory/Inclusion.lean) — The sets of a type ordered by inclusion, so that smallest, largest, bound, least upper bound and greatest lower bound apply to a collection of sets; unions are least upper bounds and intersections greatest lower bounds. Learner theorem stubs.
   - [`Aim/OrderTheory/ClosureSystem.lean`](Aim/OrderTheory/ClosureSystem.lean) — Closure systems and the set generated by a seed: the smallest member containing it, its induction principle, closure operators, and the closure systems given by "closed under" conditions. Learner theorem stubs.
   - [`Aim/OrderTheory/SetOrder.lean`](Aim/OrderTheory/SetOrder.lean) — Separation and Egli–Milner comparisons of sets; learner theorem stubs.
   - [`Aim/OrderTheory/Intervals.lean`](Aim/OrderTheory/Intervals.lean) — Intervals and rays as sets, with membership and endpoint theorem stubs over the required order interfaces.
   - [`Aim/OrderTheory/Bounds/Completeness.lean`](Aim/OrderTheory/Bounds/Completeness.lean) — The least-upper-bound property and its consequences; dense orders.
   - [`Aim/OrderTheory/DirectedSets/`](Aim/OrderTheory/DirectedSets/DirectedSetsAggregator.lean) — Placeholder for directed sets: an [interface file](Aim/OrderTheory/DirectedSets/Interface/DirectedSet.lean) and a [theorem file](Aim/OrderTheory/DirectedSets/Theorems/DirectedSet.lean), with no declarations yet.
   - [`Aim/OrderTheory/Lattices/`](Aim/OrderTheory/Lattices/LatticesAggregator.lean) — Placeholder for lattices: an [interface file](Aim/OrderTheory/Lattices/Interface/Lattice.lean) and a [theorem file](Aim/OrderTheory/Lattices/Theorems/Lattice.lean), with no declarations yet.
   - [`Aim/OrderTheory/OrderTheoryAggregator.lean`](Aim/OrderTheory/OrderTheoryAggregator.lean) — Aggregator.
10. **Algebra** (declarations directly in `namespace Aim`)
   - [`Aim/Algebra/Operations/`](Aim/Algebra/Operations/OperationsAggregator.lean) — Laws of composition after Bourbaki: the law as a mapping on pairs, opposite, induced and quotient laws, translations and laws of action. Learner theorem stubs.
   - [`Aim/Algebra/Elements/`](Aim/Algebra/Elements/ElementsAggregator.lean) — The properties an element can have under one operation: identity, absorbing, idempotent, cancellable and invertible. Learner theorem stubs.
   - [`Aim/Algebra/Laws/`](Aim/Algebra/Laws/) — One class per axiom. [`Operation.lean`](Aim/Algebra/Laws/Operation.lean): associativity, commutativity, identity, inverse, distributivity, written with `+` and `*`. The laws for any binary operation (`op.Associative`, `op.IsIdentity e`) are in [`Operations/Interface/Properties.lean`](Aim/Algebra/Operations/Interface/Properties.lean) and `Elements/`. [`Ordered.lean`](Aim/Algebra/Laws/Ordered.lean): the order compatible with `+` and `*`.
   - [`Aim/Algebra/Arithmetic/`](Aim/Algebra/Arithmetic/ArithmeticAggregator.lean) — One folder for each operation. [`Addition/`](Aim/Algebra/Arithmetic/Addition/AdditionAggregator.lean) defines `addition X`, the operation written `+` on any type, proves that each class of `+` is a law of that operation, has the tuple `(X, 0, addition X)`, and has the derived lemmas of `+`: identity and rearrangement, cancellation, order and signs. [`Multiplication/`](Aim/Algebra/Arithmetic/Multiplication/MultiplicationAggregator.lean) does the same for `multiplication X` and `(X, 1, multiplication X)`. [`Subtraction/`](Aim/Algebra/Arithmetic/Subtraction/SubtractionAggregator.lean) has the lemmas of `-x` and `a - b`, [`Division/`](Aim/Algebra/Arithmetic/Division/DivisionAggregator.lean) those of `x⁻¹` and `a / b`, and [`AbsoluteValue/`](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValueAggregator.lean) those of `abs a`. In each folder `Basic.lean` has the lemmas of the operation alone, each stated for the weakest structure that proves it, and the other files have the lemmas of the operation and order. The lemmas that were stated for a field are there too: [`Multiplication/Ring.lean`](Aim/Algebra/Arithmetic/Multiplication/Ring.lean) for a commutative ring, [`Division/Basic.lean`](Aim/Algebra/Arithmetic/Division/Basic.lean) for a commutative group with zero, and [`Division/Field.lean`](Aim/Algebra/Arithmetic/Division/Field.lean) for the ones that need both.
   - [`Aim/Algebra/Structures/Group.lean`](Aim/Algebra/Structures/Group.lean) — The bundles `AddGroup`, `AddCommGroup`, `Group` and `CommGroup`: a monoid with inverses, written with `+` and with `*`. Also `CommGroupWithZero`, and the two derived operations: `a - b` in a group written `+`, and `a / b` in a commutative group with zero.
   - [`Aim/Algebra/Structures/Field.lean`](Aim/Algebra/Structures/Field.lean) — `Field`, a commutative ring that is a commutative group with zero; `OrderedField`, a field with a linear order that is a strictly ordered ring; and `CompleteOrderedField`, the axiomatic interface for the real numbers. A type with the ten textbook laws of a field is certified with no law written.
   - [`Aim/Algebra/Structures/PositiveCone.lean`](Aim/Algebra/Structures/PositiveCone.lean) — The positive cone, a second basis for "ordered": a set of positive elements, and the order it defines. The statements that it agrees with `OrderedField` are proved in [`Theorems/PositiveCone.lean`](Aim/Algebra/Theorems/PositiveCone.lean), with the certificate that a field with a cone is an ordered field.
   - [`Aim/Algebra/Structures/OrderedFieldPresentations.lean`](Aim/Algebra/Structures/OrderedFieldPresentations.lean) — An ordered field as three books give it, one class for each primitive: `OrderedFieldLT` by `<` (Rudin), `OrderedFieldLE` by `≤` (Bourbaki), `OrderedFieldCone` by its positive elements (Lang, Olmsted). Each is certified an `OrderedField`: [`Theorems/OrderedFieldLT.lean`](Aim/Algebra/Theorems/OrderedFieldLT.lean) and [`Theorems/OrderedFieldLE.lean`](Aim/Algebra/Theorems/OrderedFieldLE.lean) (statements are learner exercises), and part 5 of `Theorems/PositiveCone.lean` (proved).
   - [`Aim/Algebra/Theorems/`](Aim/Algebra/Theorems/) — What is not the arithmetic of one operation: [`BinaryOperation`](Aim/Algebra/Theorems/BinaryOperation.lean) (distributivity as a law of `multiplication` over `addition`; proved), [`Ordered`](Aim/Algebra/Theorems/Ordered.lean) (laws of ordered structures derived from other laws; positive products in a strictly ordered ring is an open exercise), [`OrderedRing`](Aim/Algebra/Theorems/OrderedRing.lean) (a strictly ordered ring from a textbook's law of positive products), [`OrderedField`](Aim/Algebra/Theorems/OrderedField/OrderedFieldAggregator.lean) (the aggregator of the arithmetic an ordered field has), [`CompleteOrderedField`](Aim/Algebra/Theorems/CompleteOrderedField.lean).
   - [`Aim/Algebra/Numerals.lean`](Aim/Algebra/Numerals.lean) — What a numeral such as `2` means in a type with `1` and addition.
   - [`Aim/Algebra/Archimedean.lean`](Aim/Algebra/Archimedean.lean) — The cast from the natural numbers and the Archimedean property. The one Algebra file that imports a number system.
   - [`Aim/Algebra/OrderedField_Lemmas.md`](Aim/Algebra/OrderedField_Lemmas.md) — Statement-only worklist of derived lemmas.
   - [Algebraic identities](Aim/Algebra/Theorems/Identities/) — [Gray’s Lemma 1.1](Aim/Algebra/READINGS.MD#lemma-11) is an open exercise over a commutative ring.
   - [`Aim/Algebra/UniversalAlgebra/CongruenceRelations/CongruenceRelations.lean`](Aim/Algebra/UniversalAlgebra/CongruenceRelations/CongruenceRelations.lean) — Placeholder for congruence relations. No declarations yet.
   - [`Aim/Algebra/AlgebraAggregator.lean`](Aim/Algebra/AlgebraAggregator.lean) — Aggregator; its docstring describes the layout.
11. **Peano Systems** (class `Aim.PeanoSystem`)
   - [`Aim/PeanoSystem/Interface/PeanoSystem.lean`](Aim/PeanoSystem/Interface/PeanoSystem.lean) — Base element, successor, and the three Peano axioms; the base is not named.
   - [`Aim/PeanoSystem/Theorems/Recursion.lean`](Aim/PeanoSystem/Theorems/Recursion.lean) — The recursion theorem and `recurse`.
   - [`Aim/PeanoSystem/PeanoSystemAggregator.lean`](Aim/PeanoSystem/PeanoSystemAggregator.lean) — Aggregator.
12. **Number Systems** (class `Aim.NaturalNumbers`, construction `Aim.LeanNat`)
   - [`Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean`](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean) — A Peano system whose base element is written `0`.
   - [`Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean`](Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean) — `a ^ b` on the natural numbers, from the two equations of the contract; seven statements, the proofs open.
   - [`Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/`](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/) — Lean's `Nat` as the first construction, with its `Satisfies` certificate.
   - [`Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean`](Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean) — The addition of the natural numbers as a binary operation, with its general laws in one file. [`NaturalNumberMultiplication.lean`](Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberMultiplication.lean) does the same for multiplication, as learner theorem stubs.
   - [`Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean`](Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean) and [`Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean`](Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean) — The monoids `(N, 0, +)` and `(N, 1, ·)`, each as a certificate and as a tuple.
   - [`Aim/NumberSystems/NaturalNumbers/NaturalNumbersAggregator.lean`](Aim/NumberSystems/NaturalNumbers/NaturalNumbersAggregator.lean) and [`Aim/NumberSystems/NumberSystemsAggregator.lean`](Aim/NumberSystems/NumberSystemsAggregator.lean) — Aggregators.
   - [`Aim/NumberSystems/READINGS.MD`](Aim/NumberSystems/READINGS.MD) — Reading guide: Landau for the natural numbers, Feferman for the number systems.
   - [`Aim/Sequences/`](Aim/Sequences/SequencesAggregator.lean) — `Sequence N B`, a sequence in a set, as a `Function` from the natural numbers; finite sequences, sequences defined by recursion, partial sums and progressions. In its own folder, after both functions and the natural numbers.
   - Design: [`architecture/natural-numbers.md`](architecture/natural-numbers.md). $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$ are not started.
   - Planned real-number developments: Dedekind cuts, interval arithmetic, Cauchy sequences, Cantor nested intervals, and dyads. These are deferred; their precise representations and comparison isomorphisms will be developed later against the shared complete-ordered-field interface.
13. **Proof Theory** (declarations directly in `namespace Aim`; after Ono, *Proof Theory and Algebra in Logic*, chapter 1. Section 1.1 is declared; the three sequent files are placeholders with no declarations yet)
   - [`Aim/ProofTheory/Formula.lean`](Aim/ProofTheory/Formula.lean) — Formulas of propositional logic: variables, the constant `0`, `α ⋎ β`, `α ⋏ β`, `α ⟶ β`, and `∼α` as an abbreviation of `α ⟶ 0`.
   - [`Aim/ProofTheory/Tautology.lean`](Aim/ProofTheory/Tautology.lean) — Assignments, the truth value of a formula by the truth tables, and tautologies.
   - [`Aim/ProofTheory/HKAxiomSchemes.lean`](Aim/ProofTheory/HKAxiomSchemes.lean) — The Hilbert-style system $\mathsf{HK}$ for classical logic: the twelve axiom schemes as functions, `HKAxiom`, and `HKProvable` with modus ponens.
   - [`Aim/ProofTheory/HKTheorems.lean`](Aim/ProofTheory/HKTheorems.lean) — Example 1.1 and Lemma 1.1 (a formula provable in $\mathsf{HK}$ is a tautology). Learner theorem stubs.
   - [`Aim/ProofTheory/LKAxiomSchemes.lean`](Aim/ProofTheory/LKAxiomSchemes.lean) — The sequent system $\mathsf{LK}$ for classical logic: initial sequents and rules.
   - [`Aim/ProofTheory/LKStarAxiomSchemes.lean`](Aim/ProofTheory/LKStarAxiomSchemes.lean) — The invertible sequent system $\mathsf{LK}^*$: initial sequents and rules.
   - [`Aim/ProofTheory/LJAxiomSchemes.lean`](Aim/ProofTheory/LJAxiomSchemes.lean) — The sequent system $\mathsf{LJ}$ for intuitionistic logic: initial sequents and rules.
   - [`Aim/ProofTheory/ProofTheoryAggregator.lean`](Aim/ProofTheory/ProofTheoryAggregator.lean) — Aggregator.
14. **Model Theory** (after Marker, *Model Theory: An Introduction*)
   - [`Aim/ModelTheory/LanguageStructure.lean`](Aim/ModelTheory/LanguageStructure.lean) — Languages and their structures (Definitions 1.1.1 and 1.1.2).
   - [`Aim/ModelTheory/ModelTheoryAggregator.lean`](Aim/ModelTheory/ModelTheoryAggregator.lean) — Aggregator.
15. **Metric Spaces** (declarations in `namespace Aim`; the type's own operations will be in `Aim.MetricSpace`)
   - [`Aim/MetricSpaces/Metric/Metric.lean`](Aim/MetricSpaces/Metric/Metric.lean) — What a metric is, the theorems that hold for every metric, and examples of metrics. It does not depend on topology. The first definitions are being written.
   - [`Aim/MetricSpaces/Metric/MetricAggregator.lean`](Aim/MetricSpaces/Metric/MetricAggregator.lean) — Aggregator.
   - [`Aim/MetricSpaces/Spaces/MetricSpaces.lean`](Aim/MetricSpaces/Spaces/MetricSpaces.lean) — The class `MetricSpace`, which carries its topology, and the real line `MetricSpaces.RealLine`.
   - [`Aim/MetricSpaces/Spaces/MetricBalls.lean`](Aim/MetricSpaces/Spaces/MetricBalls.lean) — Balls, and the theorems that hand back a positive radius. No declarations yet.
   - [`Aim/MetricSpaces/Spaces/MetricSubsets.lean`](Aim/MetricSpaces/Spaces/MetricSubsets.lean) — Subsets of a metric space. No declarations yet.
   - [`Aim/MetricSpaces/Spaces/MetricPointLike.lean`](Aim/MetricSpaces/Spaces/MetricPointLike.lean) — Point functions and pointlike functions (Ó Searcóid, section 1.2). No declarations yet.
   - [`Aim/MetricSpaces/Spaces/MetricIsometries.lean`](Aim/MetricSpaces/Spaces/MetricIsometries.lean) — Isometries of metric spaces (Ó Searcóid, section 1.4). No declarations yet.
   - [`Aim/MetricSpaces/Spaces/SpacesAggregator.lean`](Aim/MetricSpaces/Spaces/SpacesAggregator.lean) — Aggregator.
   - [`Aim/MetricSpaces/Sequence/CauchySequence.lean`](Aim/MetricSpaces/Sequence/CauchySequence.lean) — `MetricSpace.IsCauchy`, a Cauchy sequence in a metric space, stated with the distance. The definition only.
   - [`Aim/MetricSpaces/Sequence/SequenceAggregator.lean`](Aim/MetricSpaces/Sequence/SequenceAggregator.lean) — Aggregator.
   - [`Aim/MetricSpaces/MetricSpacesAggregator.lean`](Aim/MetricSpaces/MetricSpacesAggregator.lean) — Aggregator.
   - Design: [`architecture/spaces-and-euclidean-notes.md`](architecture/spaces-and-euclidean-notes.md).
16. **Topology** (`namespace Aim`; stubs)
   - [`Aim/Topology/Topology/Topology.lean`](Aim/Topology/Topology/Topology.lean) — Topologies and their open-set axioms.
   - [`Aim/Topology/TopologicalSpaces/TopologicalSpace.lean`](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean) — Topological spaces, open/closed sets, bases, interior, closure, Hausdorff spaces.
   - [`Aim/Topology/Continuity.lean`](Aim/Topology/Continuity.lean) — Continuous maps, homeomorphisms, subspaces, products.
   - [`Aim/Topology/Compactness.lean`](Aim/Topology/Compactness.lean) — Open covers, finite subcovers, compact subsets.
   - [`Aim/Topology/Connectedness.lean`](Aim/Topology/Connectedness.lean) — Connected and path-connected spaces.
   - [`Aim/Topology/Filters/`](Aim/Topology/Filters/FiltersAggregator.lean) — Placeholder for filters and the words "eventually" and "frequently": an [interface file](Aim/Topology/Filters/Interface/Filter.lean) and a [theorem file](Aim/Topology/Filters/Theorems/Filter.lean), with no declarations yet.
   - [`Aim/Topology/TopologyAggregator.lean`](Aim/Topology/TopologyAggregator.lean) — Aggregator.
17. **Normed Spaces** (declarations in `namespace Aim`)
   - [`Aim/NormedSpaces/Norms/Norm.lean`](Aim/NormedSpaces/Norms/Norm.lean) — What a norm on a vector space is, the theorems that hold for every norm, and examples of norms (Ó Searcóid, section 1.7). It imports the vector space and the metric and does not depend on topology. Holds the structure `Norm` and `Norm.inducedMetric`, the metric determined by a norm (Theorem 1.7.2); its five parts are open.
   - [`Aim/NormedSpaces/Norms/NormsAggregator.lean`](Aim/NormedSpaces/Norms/NormsAggregator.lean) — Aggregator.
   - [`Aim/NormedSpaces/Spaces/NormedSpaces.lean`](Aim/NormedSpaces/Spaces/NormedSpaces.lean) — The class `NormedSpace`, a vector space for which a norm has been specified, and `NormedSpace.toNorm`.
   - [`Aim/NormedSpaces/Spaces/NormedR2.lean`](Aim/NormedSpaces/Spaces/NormedR2.lean) — `NormedSpaces.R2`, the first normed space: the vectors with two entries with the Euclidean norm. Its four axioms are open.
   - [`Aim/NormedSpaces/Spaces/SpacesAggregator.lean`](Aim/NormedSpaces/Spaces/SpacesAggregator.lean) — Aggregator.
   - [`Aim/NormedSpaces/NormedSpacesAggregator.lean`](Aim/NormedSpaces/NormedSpacesAggregator.lean) — Aggregator.
18. **Banach Spaces** (`namespace Aim`; scaffold, no declarations)
   - [`Aim/BanachSpaces/Spaces/BanachSpaces.lean`](Aim/BanachSpaces/Spaces/BanachSpaces.lean) — The Banach space, a normed space that is complete as a metric space. No declarations yet.
   - [`Aim/BanachSpaces/Spaces/SpacesAggregator.lean`](Aim/BanachSpaces/Spaces/SpacesAggregator.lean) — Aggregator.
   - [`Aim/BanachSpaces/BanachSpacesAggregator.lean`](Aim/BanachSpaces/BanachSpacesAggregator.lean) — Aggregator.
19. **Real Analysis** (stubs)
   - [`Aim/Analysis/Sequences/CauchySequences.lean`](Aim/Analysis/Sequences/CauchySequences.lean) — `Sequence.IsCauchy`, a Cauchy sequence in an ordered field, stated with the absolute value. The definition only.
   - [`Aim/Analysis/Sequences/SequencesAggregator.lean`](Aim/Analysis/Sequences/SequencesAggregator.lean) — Aggregator.
   - [`Aim/Analysis/Series.lean`](Aim/Analysis/Series.lean) — Infinite series, Root/Ratio/Comparison tests.
   - [`Aim/Analysis/Limits.lean`](Aim/Analysis/Limits.lean) — $\varepsilon$-$\delta$ functional limits, continuity, IVT, EVT.
   - [`Aim/Analysis/Derivative.lean`](Aim/Analysis/Derivative.lean) — Differentiation, Rolle's Theorem, Mean Value Theorem, Taylor's Theorem.
   - [`Aim/Analysis/Integral.lean`](Aim/Analysis/Integral.lean) — Darboux/Riemann integration and the Fundamental Theorem of Calculus.
   - [`Aim/Analysis/Discrete/Discrete.lean`](Aim/Analysis/Discrete/Discrete.lean) — Discrete analysis scaffold.
   - [`Aim/Analysis/Discrete/DiscreteAggregator.lean`](Aim/Analysis/Discrete/DiscreteAggregator.lean) — Discrete analysis aggregator.
   - [`Aim/Analysis/Euclidean/Euclidean.lean`](Aim/Analysis/Euclidean/Euclidean.lean) — The Euclidean norm, metric and space on the vectors with `n` entries; the proofs are open. The square root comes from `Aim/Borrowed/SquareRoot.lean`.
   - [`Aim/Analysis/ComplexPlane/ComplexPlane.lean`](Aim/Analysis/ComplexPlane/ComplexPlane.lean) — `Complex F`, a complex number with real part `re` and imaginary part `im` in `F`, with addition, multiplication and multiplication by a real scalar. The definitions only; no theorems yet.
   - [`Aim/Analysis/ComplexPlane/ComplexPlaneAggregator.lean`](Aim/Analysis/ComplexPlane/ComplexPlaneAggregator.lean) — Complex plane aggregator.
   - [`Aim/Analysis/AnalysisAggregator.lean`](Aim/Analysis/AnalysisAggregator.lean) — Aggregator.
20. **Differential Equations** (placeholders)
   - A sibling of analysis, because it depends on both analysis and linear algebra. Each theorem has one home: Picard's theorem lives here and cites the contraction mapping theorem in analysis.
   - [`Aim/DifferentialEquations/ODE/`](Aim/DifferentialEquations/ODE/) — Ordinary differential equations, one placeholder file per subfolder: `FirstOrder`, `LinearHigherOrder`, `Systems`, `ExistenceUniqueness`, `Qualitative`, `Series`, `Laplace`.
   - [`Aim/DifferentialEquations/ODE/ODEAggregator.lean`](Aim/DifferentialEquations/ODE/ODEAggregator.lean) and [`Aim/DifferentialEquations/DifferentialEquationsAggregator.lean`](Aim/DifferentialEquations/DifferentialEquationsAggregator.lean) — Aggregators. The second states the prerequisites.
   - Partial differential equations and delay equations will be siblings of `ODE/`; Fourier series and transforms will be a subject of their own. None is started.
21. **Lie Theory** (placeholder)
   - [`Aim/LieTheory/LieTheory.lean`](Aim/LieTheory/LieTheory.lean) — Placeholder; no declarations yet. Source book: John Stillwell, *Naive Lie Theory*.
   - [`Aim/LieTheory/LieTheoryAggregator.lean`](Aim/LieTheory/LieTheoryAggregator.lean) — Aggregator.
22. **Category Theory** (paused 19 December 2026; backlog item CAT-001)
   - [`Aim/CategoryTheory/MetaCategory.lean`](Aim/CategoryTheory/MetaCategory.lean) — Mac Lane's metagraph and metacategory (chapter I, §1) in the namespace `Aim.MetaCategory`: arrows, identity, composition, and the associativity and unit laws as theorems.
   - [`Aim/CategoryTheory/CategoryTheory.lean`](Aim/CategoryTheory/CategoryTheory.lean) — Placeholder for the definition of a category (§2 onward); no declarations yet. Source book: Saunders Mac Lane, *Categories for the Working Mathematician*.
   - [`Aim/CategoryTheory/READINGS.MD`](Aim/CategoryTheory/READINGS.MD) — Reading guide: Mac Lane, where the reading stands, the sections of chapter I, the pages read, and the points where the book and Lean differ.
   - [`Aim/CategoryTheory/CONTINUE.md`](Aim/CategoryTheory/CONTINUE.md) — The prompt to paste into a new session to take the subject up again.
   - [`Aim/CategoryTheory/CategoryTheoryAggregator.lean`](Aim/CategoryTheory/CategoryTheoryAggregator.lean) — Aggregator.
23. **Formal Concept Analysis** (parked; not part of the build)
   - [`Parked/`](Parked/README.md) — Parked on 16 December 2026: complete lattices, antitone Galois connections, formal contexts and concepts, and context reduction, after Ganter and Wille through §1.2. `lake build Parked` checks them. Definitions come back under `Aim/` one section at a time as it is read (FCA-001 in `TODO.md`).
24. **Borrowed** (declarations directly in `namespace Aim`)
   - Functions used before the project can construct them. Each file says what is borrowed and what repays it. No `axiom`.
   - [`Aim/Borrowed/SquareRoot.lean`](Aim/Borrowed/SquareRoot.lean) — `sqrtNonneg`, chosen from the open statement `exists_nonneg_square_root`, and its two properties `sqrtNonneg_spec`.
   - [`Aim/Borrowed/Power.lean`](Aim/Borrowed/Power.lean) — `x ^ n` with the exponent in Lean's `Nat`, so that `x ^ 2` can be written; `pow_zero`, `pow_succ` and `pow_two`, all proved.
   - [`Aim/Borrowed/BorrowedAggregator.lean`](Aim/Borrowed/BorrowedAggregator.lean) — Aggregator, with the table of what is borrowed.
25. **Number Theory**
   - [Number theory modules](Aim/NumberTheory/NumberTheoryAggregator.lean) — Elementary number theory, Diophantine equations and binary quadratic forms. No declarations yet.
   - [Reading guide](Aim/NumberTheory/READINGS.MD) — Gray on sums of squares, proper representation and discriminants.

## Calculus, linear algebra, and coordinate vectors

- [`Aim/Analysis/Calculus/Calculus.lean`](Aim/Analysis/Calculus/Calculus.lean)
  is the scaffold for calculus definitions, theorem statements, and computational
  techniques. Proofs can be deferred; definitions and results are shared with the
  surrounding analysis development.
- [`Aim/Algebra/FiniteVectorSpaces/FiniteVectorSpaces.lean`](Aim/Algebra/FiniteVectorSpaces/FiniteVectorSpaces.lean)
  is the scaffold for linear algebra theory: vector spaces, subspaces, span,
  independence, bases, dimension, and linear maps. "Finite" means finite-dimensional,
  not a finite underlying set.
- [`Aim/Algebra/CoordinateSpace/CoordinateSpace.lean`](Aim/Algebra/CoordinateSpace/CoordinateSpace.lean)
  holds `Vector F n`, the vectors with `n` entries in a field, the coordinate
  spaces `Rn`, `R1`, `R2` and `R3`, the standard basis vectors, the dot product
  and the cross product. The class of a vector space is
  [`Aim/Algebra/Structures/VectorSpace.lean`](Aim/Algebra/Structures/VectorSpace.lean),
  the operations on vectors and their laws are in
  [`Aim/Algebra/CoordinateSpace/VectorOperations.lean`](Aim/Algebra/CoordinateSpace/VectorOperations.lean),
  and the first vector space, `VectorSpaces.R2`, is in
  [`Aim/Algebra/CoordinateSpace/R2.lean`](Aim/Algebra/CoordinateSpace/R2.lean).
  The second, `VectorSpaces.R3`, is in
  [`Aim/Algebra/CoordinateSpace/R3.lean`](Aim/Algebra/CoordinateSpace/R3.lean).
  Worked examples with particular vectors go in
  [`Aim/Algebra/CoordinateSpace/Examples.lean`](Aim/Algebra/CoordinateSpace/Examples.lean),
  which has a section for `R3`. The entry of a vector `v` at position `i` is
  written `v[i]` or `v i`.
  It holds what works over any field. Lengths, angles and the Euclidean distance
  need the order of the scalars and are in
  [`Aim/Analysis/Euclidean/Euclidean.lean`](Aim/Analysis/Euclidean/Euclidean.lean).
  These two replace the former top-level `Aim/Vectors` scaffold.

These are organizational scaffolds, not implemented mathematical theories. Existing
calculus and geometry flashcards retain their current locations.

The [TeX series](notes/README.md) begins with **Volume 1 — Foundations**.
Each of its four books has an optional *Associated Theorems* companion.
The volume sets the reading order. Only books and companions build as PDFs.
The [Docker build](notes/README.md#docker-build) runs locally and in GitHub
Actions, where the PDFs are available as the **foundations** artifact.

## Notation and conventions

[`Aim/Common/conventions.json`](Aim/Common/conventions.json) is the single source for how letters are used, where the Lean departs from standard notation, how declarations are named (a local summary of the Lean and Mathlib naming conventions, with links to both), and the project's conventions. [`Aim/Common/Notation.tex`](Aim/Common/Notation.tex) is generated from it.

```bash
python scripts/build_notation.py      # regenerate the notation page
python scripts/check_conventions.py   # check the Lean sources against the conventions
```

## Planning and proof progress

[TODO.md](TODO.md) indexes agreed work and deferred decisions; the creation and
review policy is in [AGENTS.md](AGENTS.md#todo-creation-and-review). Existing
learner proofs are tracked in Lean rather than duplicated as backlog entries.

```bash
python scripts/proof_status.py                      # counts by top-level folder
python scripts/proof_status.py --folder SetTheory --files
python scripts/proof_status.py --build              # build first, then count
```

Counts are of named proof declarations. A declaration without
`sorry` or `admit` is only a source-level completion candidate: compilation and
transitive dependencies are separate questions. No background TODO monitoring
is scheduled.

Instances are counted apart, since 20 December 2026. An instance with `sorry`
or `admit` is a hole and is in the counts. An instance without one is in the
last column only, outside the total and the percentage: most instances supply
an operation or bundle a structure and prove nothing. A count recorded before
that date had every instance in the total; it is the count of today plus the
last column.

The transitive question is answered from the compiled project:

```bash
python scripts/sorry_audit.py                       # build, then report
python scripts/sorry_audit.py --folder Algebra      # list one top-level folder
python scripts/sorry_audit.py --module Aim.Relations.RelationsAggregator
python scripts/sorry_audit.py --full                # name every open proof
```

It lists each theorem and instance that has no `sorry` of its own and still
rests on a declaration that has one, names those declarations, and orders the
open proofs by how many theorems and instances rest on them. It also reports a
`sorry` that stands for a value or is part of a statement. `--module` reads
one part of the project while another file does not compile. An `example`
(and so an `exercise`) leaves no declaration behind and is not seen.

## Proof atlas

[`site/proof-map/`](site/proof-map/index.html) is a page that draws every
declaration of the library on a wheel: one sector for each top-level folder of
`Aim/`, divided by module, with one mark for each declaration. Selecting a mark
shows its statement, what its statement and its proof cite, and a link to its
line in the source. A gold diamond is a declaration with a `sorry` of its own.
The page is ported from the proof atlas of the `lra-lean` repository.

```bash
python scripts/proof_map.py              # build, then write site/proof-map/data.json
python scripts/proof_map.py --check      # exit 1 if the data is out of date
python -m http.server 8137 --directory site   # then open http://localhost:8137/proof-map/
```

The data are read from the compiled project by
[`scripts/ProofMap.lean`](scripts/ProofMap.lean) and are committed, because the
central site (`wsollers/wsollers.github.io`) copies `site/proof-map/` as it is
and does not build Lean.

The workflow [`proof-atlas.yml`](.github/workflows/proof-atlas.yml) keeps the
data equal to the sources on `main`. After a push that changes a Lean file it
builds the project, writes the data again, and commits the file as
`github-actions[bot]` when it has changed. So `main` can gain a commit you did
not make: run `git pull --rebase` before the next push. Running the first
command by hand is still correct and is needed only to see the page locally.
If a pull stops on a conflict in `data.json`, run the first command again and
keep its output. The public page follows at the next deploy of the central
site, which runs daily.

## Building

```bash
lake build
```
