# Project backlog

This is the index of agreed work beyond existing theorem exercises. Detailed
plans remain in their subject files; proof holes remain in Lean. Policy lives
in [AGENTS.md](AGENTS.md#todo-creation-and-review).

Statuses: **planned** (agreed, not started), **active** (under way),
**deferred** (wait for the stated trigger), **done** (completion condition met).
Listing an item does not authorize work on it in an unrelated task.

## TRIG-001 — Flashcards at every 15-degree increment

- **Status:** done (4 December 2026; local content, not published).
- **Scope:** degree/radian conversions both ways, exact sine and cosine, and
  unit-circle arc length from 0° through 360° inclusive.
- **Completion condition:** generated cards cover every 15° step, navigation
  includes them, existing IDs remain stable, and web checks pass.
- **Evidence:** [generator](flashcards/content/calculus/generate.py),
  [angle cards](flashcards/content/calculus/angles.json), and
  [exact values](flashcards/content/calculus/trig-definitions.json). Added 83
  cards; all 25 web tests pass, including KaTeX rendering. All 50 sine/cosine
  answers were numerically checked. Hosted publication is not part of this item.

## FORM-001 — Formalization flashcards before Logic

- **Status:** active (3 December 2026; local implementation complete, publication pending).
- **Scope:** add the agreed Lean proof-writing deck as the first flashcard subject.
- **Completion condition:** the cards appear before Logic in the hosted app,
  their executable examples compile with project imports, and web checks pass.
- **Evidence:** [Formalization deck](flashcards/content/formalization/README.md)
  contains 104 cards across eleven topics and 72 generated Lean examples (the
  ordered-pair topic, 20 cards and 15 examples, was added on 3 December 2026
  and is not yet checked in the hosted app). The examples
  compile with Lean 4.32.1; all 25 web tests, static UI checks, and conventions
  checks pass. Set examples may depend on imported learner proof holes.
- **Added 17 December 2026** (his request: "make sure this is in the lean
  cards trivial, contradiction"): four cards, `proof-state.inaccessible`
  (the cross in `h✝`), `basic-moves.trivial`, `basic-moves.trivial-fails`
  and `negation.contradiction-ne`. `negation.contradiction` was there
  already. The deck now has 108 cards and 74 Lean examples; the examples
  compile, the conventions check passes (311 files), and all 25 web tests
  and the static UI check pass. Not in the hosted app. Note Q479.
- **Coverage report:** `python scripts/check_builtins.py` (added 3 December
  2026) builds the project and lists the Lean built-ins its files write that no
  card shows. On 3 December 2026 it listed 58 core declarations and 8 tactics.
  The list is a report; it is not part of the completion condition.
- **Publication:** automatic approval review rejected the Sites network retry,
  requesting explicit approval to publish this payload. The live app is unchanged.

## FLASH-001 — Flashcards for sets, order, bounds, intervals and balls, relations

- **Status:** done (11 December 2026; local content, not published).
- **Requested by the user (11 December 2026):** "We need to make flashcards
  for SetTheory, Order Theory, Bounds, Interval and balls, Relations".
- **Scope:** definition and statement cards written from the Lean sources of
  `Aim/SetTheory/`, `Aim/OrderTheory/`, `Aim/MetricSpaces/Spaces/` (balls,
  bounded sets) and `Aim/Relations/`, with the function names that
  `Aim/Relations/Functions/` defines from relations. No proofs: learner holes stay
  holes.
- **Completion condition:** every one of the five subjects has cards, each
  card that names a Lean declaration is checked against the file it names,
  navigation includes the cards, existing IDs remain stable, and web checks
  pass.
- **Evidence:** [deck notes](flashcards/content/sets-order/README.md) and
  [generator](flashcards/content/sets-order/generate.py). 468 cards in 27
  topics: sets 196, order theory 119, bounds 46, intervals and balls 56,
  relations 51. 402 name a declaration, and the generator found each in its
  file. The app now has 1,854 cards; all 25 web tests pass, including KaTeX
  rendering, with the static UI, ordered-fields and conventions checks. A
  local copy of the app loaded the 1,854 cards and showed the new topics.
- **Choices made by Claude, not decided by the user:** one deck folder
  (`sets-order`) for the five subjects; new subjects Order theory, Bounds and
  extrema, and Intervals and balls placed after Functions; eighteen cards
  that state a standard fact the project has not declared yet (most planned
  under BND-001), each marked as such; no cards for
  `Aim/OrderTheory/OrderDual.lean`, which was being written that day.
- **Not done:** hosted publication, as for FORM-001. The statement on a card
  was compared with the Lean statement by reading, not by a tool.

## LOGIC-001 — One sentential core, extended to first- and second-order logic

- **Status:** planned (scope replaced 29 November 2026; implementation not
  started and needs explicit authorization).
- **Scope:** one logic that starts as propositional logic and grows by named
  extensions into first-order logic, first-order logic with equality,
  second-order logic with full and Henkin semantics, and modal logic. Distinct
  languages, `L`-structures, theories, and models. Consequence, soundness, and
  completeness are defined once; the connectives and the propositional calculus
  are stated once and inherited. Model theory and proof theory import these
  definitions.
- **Completion condition:** stages 0–5 of the design compile with their stated
  theorems proved, each stage proved before the next is scaffolded. The Peano
  test (first- and second-order axioms as sentences, the standard structure
  satisfying the first-order ones) and the ZFC syntax test pass. Modal logic
  (stage 6) and the NBG test are not required for completion.
- **Design:** [logic foundations](architecture/logic-foundations.md). Its core
  definitions were typechecked in a scratch file; no Lean file was added. Its
  seven design decisions were settled with the user on 29 November 2026.
  Decision 2 was revised on 30 November 2026: logic writes `MetaSet` and
  `MetaTuple`, the metalanguage's names, and `MetaSet` is today the typed set.
- **Roadmap constraint:** as in LOGIC-002. Stages 0–1 depend only on the
  metalanguage; model theory and proof theory follow stage 4.
- **Requested (3 December 2026):** an alias `MetaNat` for Lean's `Nat` in
  the metalanguage, to match `MetaSet` and `MetaTuple`. It would be an
  `abbrev`. It reverses "There is no `MetaNat`" in the metalanguage
  aggregator. Not written; see
  [the metalanguage note](architecture/natural-numbers.md#contract-default-model-and-certificates).
  **Superseded on 6 December 2026:** the user asked instead for `MetaNat`
  as a natural number written as text ("the Quine text version"), with the
  algorithms for cutting and replacing text under `Algorithms`. Written
  that day: `MetaNat` is an `abbrev` for `MetaList Stroke` in
  [MetaLanguage/Nat.lean](Aim/MetaLanguage/Nat.lean), with `succ`, `+`,
  `*`, `sub?`, `≤`, literals, and `toNat` and `ofNat` to and from Lean's
  `Nat`; `MetaList.cutPrefix?` and `MetaList.substitute` are in
  [Algorithms/Text.lean](Aim/MetaLanguage/Algorithms/Text.lean). No new
  collection was needed. The definitions are written; all 24 theorems (17
  and 7) are learner stubs, each proved in a scratch file. Evidence:
  `lake build`, every file under `tests/` (new:
  [tests/MetaLanguage.lean](tests/MetaLanguage.lean)) and
  `python scripts/check_conventions.py` pass;
  `python scripts/proof_status.py` counts 290 of 615 with a hole, the 266
  of before and these 24. Not done: replacing one text by another; `<`;
  any use of `MetaNat` in place of `Nat` (`MetaTuple X k` still takes
  `k : Nat`), which is not decided. The reading of "Quine" as his 1946
  paper on concatenation is Claude's; the paper is not in the library and
  was not read.
- **Context:** [metalanguage boundary](Aim/MetaLanguage/MetaLanguageAggregator.lean),
  [logic checklist](Aim/Logic/logic-todo.md), [logic readings](Aim/Logic/READINGS.MD),
  [identity/equality architecture](architecture/identity-and-equality.md).
- **Superseded scope:** this ID previously named an interface for Lean's own
  propositions with a satisfaction certificate. That scope is withdrawn; the
  design file records how it relates.

## LOGIC-002 — Plan logic foundations and validity queries

- **Status:** done (29 November 2026).
- **Scope:** plan propositional, first-order, and second-order syntax, semantics,
  proof systems, and a possible string-based validity-query interface. Distinguish
  truth in a structure, theory consequence, and logical validity; specify proof
  certificates, countermodels, and undecided outcomes where appropriate. Identify
  Lean compatibility proofs and dependencies on model, proof, and type theory.
- **Completion condition:** an agreed design records scope, semantics, solver
  limits, proof obligations, dependencies, and open decisions. No implementation
  is required for this planning item.
- **Discussion:** separate project chat, "Plan logic foundations and validity
  queries" (chat ID `01a224a9-6dcc-7440-87f3-2a363e04af03`).
- **Evidence:** [logic foundations](architecture/logic-foundations.md) records
  scope, semantics, solver limits, proof obligations, and dependencies. Its
  seven decisions were each settled with the user on 29 November 2026; three
  carry a deferred alternative with a revisit trigger. Implementation is
  tracked by LOGIC-001.
- **Roadmap constraint:** finish sets, then number systems with interfaces and
  satisfaction certificates. Substantial model/proof/type theory work follows
  analysis; this planning discussion does not change that sequence.

## LOGIC-003 — The laws of the connectives, as a full suite

- **Status:** planned (requested 13 December 2026; to be done when logic
  is resumed, not before).
- **Requested by the user (13 December 2026):** after meeting the need for
  `A ∨ B → B ∨ A` in `comparable_symm`: "add a note/todo when we do logic
  to include the whole suite of those theorems as well".
- **Scope:** the project's own statements and proofs of the standard laws
  of "and", "or", "not", "implies" and "if and only if", so that a proof
  elsewhere in the project can cite a project lemma for each.
- **The list (Claude's proposal, to be confirmed when the item is taken
  up):**
  - commutativity and associativity of "or" and of "and";
  - idempotence (`A ∨ A`, `A ∧ A`) and absorption;
  - each distributes over the other;
  - the laws with `True` and `False` (identity and domination);
  - De Morgan's two laws;
  - double negation, contraposition, and the denial of an implication;
  - "or" written as an implication (`A ∨ B` and `¬A → B`);
  - excluded middle and non-contradiction;
  - "if and only if" as two implications, and its symmetry and
    transitivity.
- **Classical and not.** Several of these have a direction that cannot be
  proved without the law of excluded middle: `¬(A ∧ B) → ¬A ∨ ¬B`,
  `¬¬A → A`, the reverse of contraposition, `(¬A → B) → A ∨ B`, and
  excluded middle itself. The rest need no axiom. Each statement should
  say which it is; `#print axioms` checks it.
- **Not decided — the level.** There are two things this can mean, and
  they are different theorems:
  1. laws about Lean's own propositions (`A B : Prop`), which is what
     `comparable_symm` needs and what a proof in order theory can cite;
  2. laws about the formulas of the logic in LOGIC-001, where
     `p ∨ q` and `q ∨ p` are two formulas that are logically equivalent
     (stage 1 of [logic foundations](architecture/logic-foundations.md),
     "Proof obligations", item 2).
  The design of LOGIC-001 builds the second and withdrew an earlier
  interface for the first. His example is the first. Which is wanted, or
  both, is his to say. Also not decided: the file, and the lemma names
  (Lean's core names are `Or.comm`, `And.comm`, `or_assoc`, `not_or` and
  so on; names declared in `namespace Aim` would sit beside them).
- **Until then:** Lean's core library, not Mathlib, has these, and a proof
  may cite them: `Or.symm`, `Or.comm`, `or_comm`, `And.comm`, `or_assoc`,
  `and_assoc`, `and_or_left`, `or_and_left`, `not_or`,
  `Classical.not_and_iff_not_or_not`, `Classical.not_not`, `Classical.em`.
  Checked in a scratch file on 13 December 2026.
- **Completion condition:** every law in the confirmed list is stated in a
  project file with a proof and no `sorry`, each marked as needing excluded
  middle or not, and `comparable_symm` and `comparable_comm_iff` in
  [Comparability.lean](Aim/OrderTheory/Comparability.lean) can be closed by
  citing project lemmas.
- **Context:** LOGIC-001; [logic checklist](Aim/Logic/logic-todo.md);
  [working notes](Aim/Topology/Topology/NOTES.md), Q257 and Q258.

## TFAE-001 — "The following are equivalent" lists

- **Status:** planned (the user, 10 December 2026: "add TFAE to the todo").
  Nothing is written.
- **Scope:** a project-owned way to state that several statements are
  equivalent, and to use any pair of them.
  - The definition: a list of statements in which every two are
    equivalent. Mathlib's is
    `def TFAE (l : List Prop) : Prop := ∀ x ∈ l, ∀ y ∈ l, x ↔ y`
    (`Mathlib/Data/List/TFAE.lean`); the project states its own.
  - The lemma that a cycle of implications, 1 → 2 → … → 1, gives the list
    (Mathlib's `tfae_of_cycle`), and a way to read one pair off a list.
- **Completion condition:** the definition and the cycle lemma are in the
  project, proved, and compile; one theorem of the project is stated with
  them; `python scripts/check_conventions.py` passes.
- **Not in scope:** Mathlib's tactics `tfae_have` and `tfae_finish` (a
  395-line file). A copy would fall under the tactics exception in
  `AGENTS.md` and is not asked for.
- **Not decided:** the file and folder; whether the project's name is
  `TFAE` or a readable one with `TFAE` as its Lean name; who writes the
  proofs.
- **Candidate first lists, named in conversation and not commitments:**
  - over an Archimedean ordered field, the least-upper-bound property,
    nested intervals, monotone convergence, Bolzano–Weierstrass and Cauchy
    completeness
    ([arithmetic-structure-ladder.md](architecture/arithmetic-structure-ladder.md),
    "Classify by equivalence");
  - "bounded" for a set on the real line, five forms: bounded above and
    below, inside a closed interval, inside a closed ball, `abs x ≤ M`,
    and the metric `IsBounded` (BND-001, 11 December 2026);
  - the limit of a sequence in a metric space: by neighborhoods, by open
    sets, by `ε`. Later, in the same shape, continuity at a point, closed
    sets and compact sets.
- **A constraint on every list:** it is stated in one setting where each
  entry makes sense and all are equivalent. The forms with sequences
  belong to metric spaces, not to topological spaces in general.
- **How it is used:** the list is the summary; each pair is also a named
  `↔` lemma, because `rw` takes an `↔` directly.
- **Context:** the working notes,
  [Q167 and Q168](Aim/Topology/Topology/NOTES.md).

## SET-001 — General relations and functions interfaces

- **Current state:** The four `Relation.lean` and `FunctionGraph.lean` files
  in [Interface](Aim/Relations/Relation/Interface/) and
  [Theorems](Aim/Relations/Relation/Theorems/) have been set aside as
  `.lean.old` beside their replacements. The [graph interface](Aim/Relations/Graph/Interface/Graph.lean)
  defines `Graph X Y` as `Set (X × Y)` and converts predicates on pairs.
  The [relation interface](Aim/Relations/Relation/Interface/Relation.lean)
  defines `Relation X Y` as `Graph X Y` and reuses those conversions with
  `Function.curry` and `Function.uncurry`. The [graph](Aim/Relations/Graph/Theorems/Graph/Predicate.lean)
  laws are proved (1 January 2027). The
  [relation](Aim/Relations/Relation/Theorems/Relation.lean) laws remain
  learner exercises. Function graph predicates and their characterizations
  are listed below.
- **Correspondences:** the [interface](Aim/Relations/Correspondence/Interface/Correspondence.lean)
  packages a graph, source and target with a containment certificate.
  [Exercises](Aim/Relations/Correspondence/Theorems/Correspondence.lean) cover
  equality, totality, surjectivity, inverses, composition and identities.
  [Validation](validation/lean/Correspondence.lean) checks the tuple syntax
  `Γ(G, A, B) h` and shows how enlarging a target can change surjectivity.
- **Properties of a relation.** The [interface](Aim/Relations/Relation/Interface/Properties.lean)
  separates ten elementary laws from their combinations on a set.
  The [exercises](Aim/Relations/Relation/Theorems/Properties.lean) relate
  pointwise definitions to graph equations, including Givant’s tests for
  equivalences and partial orders. Proofs remain open.
- **Relations as elements and operands.** The [comparisons](Aim/Relations/Relation/Interface/RelationsOnRelations.lean)
  use the existing set and relation types. [Exercises](Aim/Relations/Relation/Theorems/RelationsOnRelations.lean)
  state the inclusion order and three equivalences. The
  [full relation algebra tuples](Aim/Relations/Relation/Interface/RelationAlgebra.lean)
  have separate [law exercises](Aim/Relations/Relation/Theorems/RelationAlgebra.lean).
  The [typed and ZFC checks](validation/lean/RelationsOnRelations.lean) pass.
  See the [short reading selection](Aim/Relations/READINGS.MD#before-functions--relations-as-elements-and-operands).
  Equivalence classes, partitions and the integer quotient remain separate work.
- **Conversion checks:** [Lean validation](validation/lean/RelationConversions.lean)
  passes for the typed and scoped ZFC models using the interfaces alone.
- **Graph projections:** [Graph.lean](Aim/Relations/Graph/Interface/Graph.lean)
  defines `G.domain` and `G.range`. The symbols `π₁ G` and `π₂ G` are
  notations for them. The
  [projection theorems](Aim/Relations/Graph/Theorems/Graph/DomainRange.lean) cover
  membership, the smallest containing product, unions, intersections
  and differences. All are proved (1 January 2027).
  `Graph.exists_domain_inter_ne` gives a checked counterexample to equality
  for domain projection of an intersection.
- **Inverse graph:** [product symmetry](Aim/Relations/Product/Product.lean)
  induces [Graph.inverse](Aim/Relations/Graph/Interface/Graph.lean),
  Bourbaki's inverse of a graph (*Theory of Sets*, II, §3, no. 2, p. 78),
  called the converse until 26 December 2026. The [product](Aim/Relations/Product/Theorems/Product.lean)
  and [graph](Aim/Relations/Graph/Theorems/Graph/Inverse.lean) exercises include
  the fixed diagonal and the order isomorphism under inclusion.
- **Images, preimages, sections and fibers:** the [graph interface](Aim/Relations/Graph/Interface/Graph.lean)
  includes set-builder definitions and alternative constructions. The
  [comparison statements](Aim/Relations/Graph/Theorems/Graph/Image.lean) are proved
  (1 January 2027). The
  [set operations under image and preimage](Aim/Relations/Graph/Theorems/ImageSetOperations.lean)
  are learner exercises. The [validation examples](validation/lean/RelationConversions.lean)
  include addition and both orders of composition with its inverse.
- **Previous set model integration:** [relations](Aim/Relations/Relation/Interface/Relation.lean.old)
  and [function graphs](Aim/Relations/Functions/Interface/Function.lean) use the
  selected product model. Domain, range, image, preimage and inverse
  select the models their results need. The [consumer tests](tests/SetModelConsumers.lean)
  check typed and ZFC carriers. SET-006 adds certified functions alongside
  Lean arrows and checks the [conversions](validation/lean/FunctionConversions.lean).
- **Layout maintenance (7 December 2026):** the set interface files now live
  directly under `Aim/SetTheory/`, so consumers import, for example,
  `Aim.SetTheory.Collection`. Imports and documentation follow the new paths;
  constructions and certificates remain separate. See
  [set interfaces](architecture/set-interfaces.md).
  Evidence: `lake build`, all 12 files under `tests/`, conventions checks
  and notation generation checks pass. The Mathlib set comparison builds;
  the full validation package fails in `NaturalNumbers.lean` on a duplicate
  `pushAttr` registration, outside this path change.
- **Status:** active (started 1 December 2026 with the type of relations).
- **Direction (9 December 2026), by the user:** relations first, then
  functions; metric spaces are parked until then (ANA-001). His words: "I
  am leary of putting these in till we go through functions" and "I still
  need to know these theorems especially for higher up things". Main
  reading, as he named it: Suppes, *Axiomatic Set Theory*; Enderton,
  *Elements of Set Theory*; Givant, *Introduction to Relation Algebras*
  ("just a smidge of that one"). In the library on that day: Enderton
  (chapter 3, "Relations and Functions", pp. 35 to 65) and Givant
  (chapter 1, "The calculus of relations", pp. 1 to 27). Suppes,
  *Axiomatic Set Theory*, is not in the library; Suppes, *Introduction to
  Logic*, is. First consumers waiting in ANA-001: `range` and `Injective`
  of a function, a set used as a type, and `Map`. Sketches of the
  function file and of `Map` compiled in scratch that day and were not
  written (Q60, Q62 and Q63 of
  [the working notes](Aim/Topology/Topology/NOTES.md)). Open on that day:
  four proofs in `Aim/Relations/Relation/Theorems/` (`mem_converse_iff`,
  `converse_converse`, `totalOn_iff_subset_domain`, `totalOn_univ_iff`)
  and one in `Aim/Relations/Functions/Theorems/Graph.lean`
  (`total_and_singleValued_iff`).
- **Three statements added (9 December 2026), at the user's request**
  ("Add 3 more Relation Theorems to do while we work on this"), in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), each
  with a proof hole for him: `range_union`, `domain_converse`,
  `converse_union`. Each was proved in a scratch file first, so the
  statements are true as written. They and his proofs of `domain_union`,
  `domain_inter_subset` and `subset_domain_sdiff` were lost in the reset
  of 10 December and put back that day from the record of the session.
- **Scope:** develop relations, functions and mappings under `Aim/Relations`,
  including composition, identities, images, preimages and their set laws.
- **Layout:** [Graph](Aim/Relations/Graph/GraphAggregator.lean),
  [Relation](Aim/Relations/Relation/RelationAggregator.lean),
  [Functions](Aim/Relations/Functions/FunctionsAggregator.lean) and
  [Mappings](Aim/Relations/Mappings/MappingsAggregator.lean) share the
  [relations aggregator](Aim/Relations/RelationsAggregator.lean).
  The mapping interface and theorem files contain only boilerplate.
  The reorganization preserves existing declarations and learner exercises.
- **Completion condition:** the first agreed interfaces and law statements are
  present, documented, and compile. Learner proofs may remain explicit stubs;
  statement coverage must not be reported as proof completion.
- **Design:** [relations, functions, operations, and maps](architecture/relations-functions-maps.md)
  (written 29 November 2026). It sets the three levels, the shared vocabulary,
  the bridge theorems, the laws of operations and of relations, products,
  partitions and refinement, and the stage order. It is a design, not authorization
  to implement; its deferred parts each wait for a first consumer.
- **Decision (3 December 2026):** one definition per concept, on relations.
  A name for a function is that definition applied to `graph f`, with one
  theorem giving the textbook form. This replaces the design's rule of a
  separate definition at each level joined by bridge theorems. No Lean file
  changed: `Aim/Relations/Functions` defines only `graph` so far.
  `epigraph` and `hypograph` were added to the design's vocabulary the same
  day; they are not written and wait for convexity.
- **Context:** [set reading and development sequence](Aim/SetTheory/READINGS.MD)
  and [relations reading guide](Aim/Relations/READINGS.MD) (Feferman,
  Enderton, Jech, Tarski, Givant; written 1 December 2026; Suppes,
  *Axiomatic Set Theory*, added the same day, not in the library and not
  page-checked).
- **Progress (1 December 2026):** the folder `Aim/Relations` exists with
  [Interface/Relation.lean](Aim/Relations/Relation/Interface/Relation.lean) and its
  [aggregator](Aim/Relations/RelationsAggregator.lean). No contract class
  and no `Constructions` folder: a relation is a set of pairs, so the set
  contract already covers it. Written so far, following Feferman §2.3: the
  product of two sets `×ˢ`
  ([Product.lean](Aim/SetTheory/Product.lean), stage 0
  of the design), and the type `Relation` with `domain` and `range` (the
  start of stage 1). Their six statements are learner stubs in
  [Theorems/Product.lean](Aim/SetTheory/Theorems/Product.lean) and
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean); each was
  proved in a scratch file, so each is provable as stated. By 3 December
  2026 the learner had proved all six (no `sorry` in either file; `lake
  build` passes), and the monotonicity statement was renamed from
  `prod_subset_prod` to `prod_mono`. Examples are in
  [tests/Relations.lean](tests/Relations.lean). Also written: the pair
  `{a, b}` in [Pair.lean](Aim/SetTheory/Pair.lean),
  with three learner stubs in
  [Theorems/Pair.lean](Aim/SetTheory/Theorems/Pair.lean) (all three
  proved by the learner on 18 December 2026, with the helper lemma
  `pair_members_of_eq`; no `sorry` in the file, and `lake build` of the
  Kuratowski pair, which imports it, passes); and the ordered
  pair contract
  ([OrderedPairInterface.lean](Aim/SetTheory/OrderedPairInterface.lean))
  with two constructions, each with a certificate: Lean's `(a, b)`
  ([LeanPair](Aim/SetTheory/Constructions/LeanPair/LeanPair.lean), one
  stub) and the Kuratowski pair `{ {a}, {a, b} }`
  ([KuratowskiPair](Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean),
  two stubs). All six stubs were proved in a scratch file. Relations use
  Lean's ordered pair directly and do not assume the contract; the
  Kuratowski pair needs both terms in one type. A ZFC Kuratowski pair
  waits for SET-002. Tuples wait for the linear algebra notes. Pair
  binders, the other
  views and operations of stage 1 are not written.
- **Progress (2 December 2026):** for IND-001 layer 2, a part of stages 2
  and 3 is written ahead of the rest of stage 1: `Relation.SingleValued`
  and `Relation.Total`
  ([Interface/FunctionGraph.lean](Aim/Relations/Graph/Interface/FunctionGraph.lean)),
  and `Aim/Relations/Functions` now exists with `graph`
  ([Interface/Function.lean](Aim/Relations/Functions/Interface/Function.lean)), six
  learner stubs ([Theorems/Graph.lean](Aim/Relations/Functions/Theorems/Graph.lean))
  and its [aggregator](Aim/Relations/Functions/FunctionsAggregator.lean). Not
  written: the converse, `Injective`, `SurjectiveOn`, `TotalOn`, the
  duality theorems, `IsFunctionGraph`, the other views of a function, and
  every later stage.
- **Progress (3 December 2026):** the user limited this pass to what the
  natural numbers use. Written: `Relation.converse`
  ([Interface/Relation.lean](Aim/Relations/Relation/Interface/Relation.lean)) and
  `Relation.TotalOn`
  ([Interface/FunctionGraph.lean](Aim/Relations/Graph/Interface/FunctionGraph.lean)),
  with four learner stubs: `mem_converse_iff` and `converse_converse` in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), and
  `totalOn_iff_subset_domain` and `totalOn_univ_iff` in the new
  [Theorems/FunctionGraph.lean](Aim/Relations/Relation/Theorems/FunctionGraph.lean).
  All four were proved in a scratch file. `lake build` passes. The
  deviation `R⁻¹` → `R.converse` is in `Aim/Common/conventions.json`.
  Still not written then (image and preimage came on 11 December 2026,
  below): image, preimage, composition, identity, restrictions,
  `Injective`, `SurjectiveOn`, the duality theorems, `IsFunctionGraph`,
  the other views of a function, and every later stage. The six stubs in
  `Aim/Relations/Functions/Theorems/Graph.lean` are still open.
- **Progress (8 December 2026): a first part of track A, on the user's
  instruction ("i meant implement them").** Written, with every proof:
  `BinaryOperation` and the general laws `Associative`, `Commutative`,
  `IsLeftIdentity`, `IsRightIdentity`, `IsIdentity`, `HasIdentity`,
  `IsLeftAbsorbing`, `IsRightAbsorbing`, `IsAbsorbing`,
  `LeftDistributiveOver`, `RightDistributiveOver`, `DistributiveOver`, and
  the operations `addition` and `multiplication`, in
  [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean); the theorems
  proved once (uniqueness of the identity and of the absorbing element,
  one side from the other under commutativity) and one `_iff` theorem for
  each of twelve law classes, in
  [Theorems/BinaryOperation.lean](Aim/Algebra/Theorems/BinaryOperation.lean);
  `BinaryOperation.toRelation` in
  [Interface/LawOfComposition.lean](Aim/Algebra/Operations/Interface/LawOfComposition.lean) and
  the operation certificate (total, single-valued) in
  [Theorems/LawOfComposition.lean](Aim/Algebra/Operations/Theorems/LawOfComposition.lean),
  both moved there on 26 December 2026. The
  classes are unchanged and proofs keep citing them. Evidence:
  `lake build Aim.Algebra.AlgebraAggregator Aim.Relations.Functions.FunctionsAggregator`
  succeeds, [tests/Operations.lean](tests/Operations.lean) compiles, the
  conventions check passes, and `#print axioms` shows no `sorryAx` under
  the new theorems. The full `lake build` stops at
  `Aim/MetricSpaces/Spaces/MetricSpaces.lean`, in a proof the user is
  writing. Not written from track A: `Idempotent`, the inverse and
  cancellation laws, absorption between two operations, the laws of a
  unary operation, the remaining theorems proved once, and the
  certificate that restates the set theorems. Track B is not started.
  The background is Part 1b of
  [algebra moves and certificates](architecture/algebra-moves-and-certificates.md).
- **Reading (9 December 2026):** printed pages 60 to 66 and 69 of the
  relations reading, from the user's photographs, are transcribed in
  [notes/transcriptions](notes/transcriptions/relations-and-functions-pages-60-66-69.tex)
  (Definitions 4 to 18, Theorems 5 to 41; the transcription does not name
  the book, and the user named Suppes). The
  [relations reading guide](Aim/Relations/READINGS.MD) now lists those
  pages as read and keeps **verify** on the rest of Suppes. Mapped against
  `Aim/Relations`, with no Lean file changed: range and converse are
  written; `mem_converse_iff` and `converse_converse` are Theorems 11 and
  14 and are still open; Theorems 12 and 19 hold by the type. Named in the
  design and not written: composition, restriction, image, the identity
  relation and the kinds of relations. Not in the design: the field of a
  relation, "connected in `A`", and 21 of the 37 theorems. This is a
  record of the reading, not a decision to add them.
- **Direction (9 December 2026), by the user, on the scope of the
  relations reading.** His words: "Suppes had theorems in there that will
  be important in Measure theory and topology. Now Givant. Page 2:
  Relation =, Relation order via inclusion, and proper inclusion. The 4
  natural reloations Empty, Cartesian, Identity, Diversity. then page 5
  through 16. then 28 through 34. (his exercises often include
  interesting theorems). We should also include the projection operators
  PI(x), PI(y). That leaves equivalence relations, classes, partitions for
  another day." Those pages of Givant were read in the library that day
  and are listed, page by page, in the
  [relations reading guide](Aim/Relations/READINGS.MD), with the
  projections (Halmos, *Naive Set Theory*, p. 27). No Lean file changed.
  Against the Lean and the design:
  - Already there, because a relation is a set: equality, inclusion, `∅`,
    `Set.univ`, union, intersection, complement, difference, symmetric
    difference, and their laws in `Aim/SetTheory/Theorems/`.
  - Written: the converse. Its first involution law is the open stub
    `converse_converse`.
  - Named in the design and not written: composition with its
    associative, identity and second involution laws; `Relation.id A`;
    the kinds of relations; `Injective`; the projections as
    `Prod.fst` and `Prod.snd`, whose link to the domain and the range
    needs the image of a set under a function.
  - Not in the design: proper inclusion `⊂`; the diversity relation; the
    relational sum `†` with its laws and inequalities; the distributive
    laws of composition and of the converse; the De Morgan–Tarski laws;
    Givant's §1.4 form of each property as an inclusion between relations
    (for example transitive iff `R.comp R ⊆ R`); exercises 1.13 and 1.16
    to 1.19.
  - Left for another day, by the user: equivalence relations, classes and
    partitions. That covers the equivalence equations on p. 13 and
    exercises 1.13 (second half), 1.14 and 1.15.
  The order is in the section "Ranking order" of the
  [relations reading guide](Aim/Relations/READINGS.MD), made the same day
  at the user's request: twelve ranks, from the two open converse stubs
  (rank 1) through image (4), projections (5), composition (6), identity
  (7), restriction (8) and the kinds of relations (9), to the relational
  sum (11) and the equivalence material left for another day (12). It is
  an order and not authorization: which ranks become Lean statements, and
  who writes them, is the user's decision.
- **Progress (9 December 2026): rank 1 is proved, by the learner.**
  `mem_converse_iff` and `converse_converse` in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean).
  Evidence: `lake build Aim.Relations.Relation.Theorems.Relation` succeeds, the
  file has no `sorry`, and the conventions check passes. His questions on
  the way are Q72 to Q77 of
  [the working notes](Aim/Topology/Topology/NOTES.md). Still open:
  `totalOn_iff_subset_domain` and `totalOn_univ_iff` in
  `Aim/Relations/Relation/Theorems/FunctionGraph.lean`, and one stub in
  `Aim/Relations/Functions/Theorems/Graph.lean`.
- **Progress (9 December 2026, later): the first half of rank 2 is
  stated, on the user's instruction ("Add the next three theorems for
  relations").** The learner proved `totalOn_iff_subset_domain` that day.
  Written as learner stubs in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), with no
  new definition: `domain_union`, `domain_inter_subset` and
  `subset_domain_sdiff` (Suppes, Theorems 5, 6 and 7, p. 60). Each was
  proved in a scratch file from `mem_domain_iff` and the membership
  lemmas, so each is provable as stated. Evidence:
  `lake build Aim.Relations.Relation.Theorems.Relation` succeeds with three
  `sorry` warnings, and the conventions check passes. Not written: the
  second half of rank 2, the same three statements for the range (Suppes,
  Theorems 8, 9 and 10). Still open besides these three: `totalOn_univ_iff`
  and one stub in `Aim/Relations/Functions/Theorems/Graph.lean`.

- **Progress (11 December 2026): image, preimage and range, on the user's
  instruction.** While planning bounds for sequences (BND-001) he said
  "Well to save work i think we add range image etc to relation", and
  then "Yeah. Add them to relation and function." This lifts his word of
  9 December for these names only. Written: `Relation.image` and
  `Relation.preimage` in
  [Interface/Relation.lean](Aim/Relations/Relation/Interface/Relation.lean);
  `range`, `image` and `preimage` of a function, each the relation's
  definition applied to `graph f`, in
  [Interface/Function.lean](Aim/Relations/Functions/Interface/Function.lean). Stated
  as learner holes: `mem_image_iff`, `mem_preimage_iff`,
  `range_eq_image_univ`, `domain_eq_preimage_univ` and
  `preimage_eq_image_converse` in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), and
  `mem_range_iff`, `mem_image_iff`, `mem_preimage_iff` and
  `range_eq_image_univ` in the new
  [Theorems/Image.lean](Aim/Relations/Functions/Theorems/Image.lean). Evidence:
  `lake build` completes (227 jobs), the conventions check passes, and
  all nine statements were proved in a scratch file. Proof count after:
  Relations 11 of 19, Functions 7 of 12. Still parked: `Map A B`, a set
  used as a type, composition, identity, restrictions, the fiber,
  `Injective`, `SurjectiveOn`. Not written: `Family.range F = range F`
  (true, proved in scratch; `Family.lean` does not import functions).
- **Progress (12 December 2026): the five image and preimage holes in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean) are
  proved by the learner:** `mem_image_iff`, `mem_preimage_iff`,
  `range_eq_image_univ`, `domain_eq_preimage_univ` and
  `preimage_eq_image_converse`. He also stated `mem_relation`, the five
  membership lemmas of the file joined by `∧` for use with
  `simp only [mem_relation]`, and left its proof to Claude ("I leave
  proof of mem_relation to you"); Claude wrote that proof. Evidence:
  `lake build Aim.Relations.Relation.Theorems.Relation` succeeds, and the
  conventions check passes. Three holes remain in the file:
  `range_union`, `domain_converse` and `converse_union`. Proof count
  after: Relations 17 of 20. His questions on the way are Q213 to Q224
  of [the working notes](Aim/Topology/Topology/NOTES.md). The Lean is in
  his commit `00e125d` ("relation").
- Progress (12 December 2026, later): the learner proved the last three,
  `range_union`, `domain_converse` and `converse_union`. The file has no
  `sorry`. Evidence: `lake build Aim.Relations.Relation.Theorems.Relation`
  succeeds with no `sorry` warning, the conventions check passes, and
  `python scripts/proof_status.py` gives Relations 20 of 20. Notes Q227
  to Q229. Not committed at the time of writing.
- **Layout (18 December 2026), at the user's request:** three placeholder
  folders under `Aim/Relations`, each with one file that has no
  declarations and its aggregator:
  [Equivalence](Aim/Relations/Equivalence/Equivalence.lean),
  [Congruence](Aim/Relations/Congruence/Congruence.lean) and
  [Product](Aim/Relations/Product/Product.lean). The
  [relations aggregator](Aim/Relations/RelationsAggregator.lean) imports
  the three. No statement was added, so the proof count is unchanged.
  Evidence: `lake build Aim.Relations.RelationsAggregator` succeeds (18
  jobs) and the conventions check passes (317 files). Not decided: whether
  the design's `Interface/Equivalence.lean` becomes the `Equivalence/`
  folder, and what `Congruence/` may import. Notes Q531.
  **Moved (18 December 2026), by the user's word:** "Lets move Congruence
  to Algebra/UniversalAlgebra/CongruenceRelations". The placeholder is now
  [CongruenceRelations.lean](Aim/Algebra/UniversalAlgebra/CongruenceRelations/CongruenceRelations.lean),
  with its aggregator and a new `UniversalAlgebraAggregator.lean`, which
  the [algebra aggregator](Aim/Algebra/AlgebraAggregator.lean) imports.
  `Aim/Relations/Congruence/` no longer exists and the relations
  aggregator imports two folders, not three. The link "Congruence" above
  is to the old path. Notes Q534.
  **Decision (18 December 2026), by the user:** `Product/` holds
  "Initially the Cartesian product." `Set.prod` and `×ˢ` stay in
  [SetTheory/Product.lean](Aim/SetTheory/Product.lean); nothing was moved.
  He added: "we will put others in there. and possibly move some things
  but I think Products should be together." So `Product/` is the one
  place for products. The list below was agreed on 19 December 2026.
  No file move has been requested. Notes Q532 and Q533.

- **Progress on function graphs.** The [graph interface](Aim/Relations/Graph/Interface/FunctionGraph.lean)
  defines `Total`, `TotalOn`, `SingleValued`, `Surjective`, `SurjectiveOn`,
  `Injective`, `Bijective`, `IsFunctionGraph` and `BijectiveOn`.
  A relation uses these definitions directly: `R.Total` is `Graph.Total R`.
  [Validation](validation/lean/RelationConversions.lean)
  covers addition, its inverse, bijectivity and the set-relative predicates.
  The [function graph exercises](Aim/Relations/Graph/Theorems/FunctionGraph.lean)
  cover inverse duality, projections, sections, fibers, composition,
  function graphs and inverse images. The [graph theorems](Aim/Relations/Graph/Theorems/Graph/Image.lean)
  relate preimage to image under the inverse graph.

### REL-001 — Relations / Diagonal relation

- **Status** — done (25 December 2026, definition and statement).
- **Follow-up (25 December 2026)** — [BareSet](Aim/Algebra/Structures/BareSet.lean)
  abbreviates `Set`. Algebra supplies `BareSet.id` as a name for
  `Relation.id`. [PointedSet](Aim/Algebra/Structures/PointedSet.lean)
  uses the same diagonal on its underlying set.
- **Evidence** — [`Relation.id`](Aim/Relations/Relation/Interface/Relation.lean)
  abbreviates [`Graph.diagonal`](Aim/Relations/Graph/Interface/Graph.lean).
  [Composition.lean](Aim/Relations/Graph/Theorems/Composition.lean)
  contains `mem_diagonal_iff`, both projections, inverse and identity
  laws as learner exercises.
- **Completion condition** — the [relations interface](Aim/Relations/Relation/Interface/Relation.lean)
  and [theorems](Aim/Relations/Graph/Theorems/Composition.lean) compile with the
  diagonal Δ_A and its membership statement `(x, y) ∈ Relation.id A ↔ x ∈ A ∧ x = y`.
  Use the [planned identity relation](architecture/relations-functions-maps.md#standard-relations)
  for both names.

### REL-002 — Graphs of arbitrary finite arity

- **Status:** deferred. Keep [graphs](Aim/Relations/Graph/Interface/Graph.lean)
  binary for now. A binary operation on `X` uses `Graph (X × X) X`.
- **Revisit trigger:** a common representation of finite tuples is available
  and a development needs graphs with a variable number of coordinates.
- **Completion condition:** define graphs over finite tuples and state the
  correspondence with the binary case. See [products](architecture/relations-functions-maps.md#products).

### REL-003 — Equal sums and the construction of the integers

- **Status:** deferred.
- **Revisit trigger:** when starting the construction of the integers
  from pairs of natural numbers, before taking the quotient.
- **Scope:** for the addition graph `G₊`, the [composite](Aim/Relations/Graph/Interface/Graph.lean)
  `G₊.inverse.comp G₊` relates `(a, b)` and `(c, d)` exactly when
  `a + b = c + d`. Its classes are the fibers of addition. See the
  [equal-sum example](validation/lean/RelationConversions.lean).
- **Completion condition:** prove the equal-sum characterization and
  equivalence laws. For formal differences, apply the equal-sum test to
  `(a, d)` and `(c, b)`, giving `(a, b) ~ (c, d) ↔ a + d = c + b`.
  Prove the equivalence laws for this second relation separately using
  [additive cancellation](Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean)
  and use it for the integer quotient.

### PROD-001 — Relations/Product

- **Status** — active. The relative product (PROD-001d) is
  [Graph.comp](Aim/Relations/Graph/Interface/Graph.lean). Its
  [membership, image and preimage statements](Aim/Relations/Graph/Theorems/Graph/Comp.lean)
  are proved (1 January 2027).
- **First** — Cartesian product of two sets. Build on the existing
  [definition](Aim/SetTheory/Product.lean) and [lemmas](Aim/SetTheory/Theorems/Product.lean).
- **Later** — indexed product, fiber product,
  componentwise product of relations and Cartesian power. See the
  [product plan](architecture/relations-functions-maps.md#products) for each construction.
- **Completion condition** — [Relations/Product](Aim/Relations/Product/)
  exports all six constructions and their membership statements, and the
  [product aggregator](Aim/Relations/Product/ProductAggregator.lean) builds.
  Reuse existing definitions and leave learner proofs open.

## SET-002 — ZFC, NBG and TG constructions with certificates

- **Progress (21 December 2026).** The [ZFC subset certificate](Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean)
  and [ordered-pair certificate](Aim/SetTheory/Constructions/ZFCSet/Satisfies/OrderedPairInterface.lean)
  now support the scoped switch, power spaces and products (SET-008).
  The underlying axiomatic development remains active. Replacement,
  Regularity and Choice are still placeholders. NBG and TG remain deferred.

- **Status:** active for ZFC since 17 December 2026, on the user's
  instruction (the revisit trigger below was met); NBG and TG stay
  deferred (scaffolds only, 21 December 2026).
- **Started (17 December 2026).** The user's words: "Let's work through
  the construction of zfc set based on Enderton. That way we start at
  zero ... by the end of the weekend we will have notes and tex and lean
  and understand it all to start building N or doing analysis. The goal
  for the next 4 days. Put a firm foundation on things." And: "As we
  learn the topic in zfc you will then point to the same topic in typed
  set and we will review it and complete where it is sorried." So each
  topic is done twice: new in ZFC, then reviewed in the typed set with
  its open proofs closed. The basis is Enderton, *Elements of Set
  Theory*; the chapter-to-file table is in
  [the reading guide](Aim/SetTheory/READINGS.MD). The four days, Thursday
  17 to Sunday 20 December, are laid out in
  [the working notes](Aim/Topology/Topology/NOTES.md), Q500. Proposed by
  Claude and not yet confirmed by the user: the axioms as a class on a
  type `V`, printed as Enderton prints them, with the subset axioms over
  Lean predicates (so LOGIC-001 is not needed); named sets taken from
  the existence axioms by `Classical.choose`; chapter 3 left for after
  the weekend. A sketch of the first six axioms, with the uniqueness of
  the empty set and Theorem 2A, compiled in a scratch file. No Lean file
  under `Aim/` was written. The user writes the Lean statements
  himself as well as the proofs ("I write them", 17 December 2026);
  Claude gives each item in English with Enderton's page and checks what
  he writes against the book. The notes are the shared Google Doc
  "Set Theory Notes" in the Drive folder AdvancedMath (created empty,
  17 December 2026; working notes Q502).
- **Scope:** axiomatic ZFC and NBG as constructions under
  `Aim/SetTheory/Constructions/`, beside the typed set. Each proves, as its own
  theorems, that its operations behave as the set operations do, and owns a
  certificate against the set contract. Neither replaces `Aim.Set`.
- **Completion condition:** each construction states its axioms, compiles, and
  has its certificate proved. The design records how far the contract reaches
  for it: full comprehension, or the weaker contract of extensionality and
  the operations with their membership lemmas.
- **Revisit trigger:** the user starts the axiomatic set theory development.
  The first-order form depends on the ZFC syntax test of LOGIC-001.
- **Design:** [set interfaces](architecture/set-interfaces.md#constructions).
- **Dependency recorded (9 December 2026), at the user's word ("it's a
  total dependency/requirement"):** in an axiomatic construction the
  domain and the range of a relation cannot be defined until a set that
  contains every first and second term is known to exist. Enderton,
  Lemma 3D, p. 41: if `⟨x, y⟩ ∈ A` then `x` and `y` belong to `⋃⋃A`; then
  `dom R` and `ran R` are separated out of `⋃⋃R` by a subset axiom. The
  order is forced: pairing and the Kuratowski pair (Theorem 3A), the
  union axiom used twice, Lemma 3D, a subset axiom, then `dom`, `ran` and
  `fld`. The product `A × B` has the same requirement (Lemma 3B,
  Corollary 3C). The typed `Relation.domain` and `Relation.range` do not
  have it. The lemma in its Kuratowski form compiled in a scratch file
  that day and rests on `mem_kuratowskiPair_iff` and `mem_pair_iff`,
  which are open. Details:
  [relations reading guide](Aim/Relations/READINGS.MD), Enderton,
  "Relations".
- **Scaffold (29 November 2026):** the folder and its two files exist and are
  imported by the aggregator, with no declarations:
  [ZFCSet.lean](Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean) and
  [Satisfies/SetInterface.lean](Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean).
  This does not start the development; the status stays deferred. NBG has no
  folder.
- **Scaffolds for NBG and TG (21 December 2026),** on the user's
  instruction ("Add NBGSet, and TGSet as constructions in set theory. Hook
  them up with their boiler plate and wire them in"). Each has its folder
  and two files, imported by the aggregator. The construction file
  declares the primitives only, as `ZFCSet.lean` does (the type, `Mem`
  and the `∈` instance; added the same day at the user's word, "Add the
  primitives"), with no axiom of the theory; the certificate file has no
  declarations:
  [NBGSet.lean](Aim/SetTheory/Constructions/NBGSet/NBGSet.lean) with
  [Satisfies/SetInterface.lean](Aim/SetTheory/Constructions/NBGSet/Satisfies/SetInterface.lean),
  and [TGSet.lean](Aim/SetTheory/Constructions/TGSet/TGSet.lean) with
  [Satisfies/SetInterface.lean](Aim/SetTheory/Constructions/TGSet/Satisfies/SetInterface.lean).
  TG is read as Tarski–Grothendieck set theory; this adds it to the scope
  of this item beside ZFC and NBG. The scaffolds do not start either
  development: both stay deferred, with the revisit trigger above. Not
  settled for TG: its own type with the Zermelo–Fraenkel axioms restated,
  or built on `ZFCSet`.

## SET-003 — Certificate that `Aim.Set` agrees with Mathlib's `Set`

- **Status:** done (21 December 2026).
- **Scope:** in the separate `validation/mathlib` package only, show that the
  map between `Aim.Set` and Mathlib's `Set` preserves membership, inclusion,
  union, intersection, difference, complement, and the indexed and collection
  unions and intersections.
- **Completion condition:** those statements are proved and the validation
  package builds.
- **Evidence:** [validation set comparison](validation/mathlib/AimMathlibValidation/Set.lean)
  proves both round trips and all the operations in scope, including the
  bounded forms. The full validation package builds. The comparison is
  semantic. Aim keeps its own lemma names.
- **Restated by the user (21 December 2026):** "the interface we show
  externally should be a drop in replacement for leans typed set. This
  would most likely be in the validation code not the main code". Lean's
  typed set is Mathlib's `Set`; core Lean has none. Measured that day in
  the validation package: of the 16 lemma names in
  [Membership.lean](Aim/SetTheory/Theorems/Membership.lean), 7 exist in
  Mathlib under the same name and 9 do not (Mathlib writes `mem_union`,
  `mem_diff`, `mem_iUnion`, `mem_sUnion` where the project writes
  `mem_union_iff`, `mem_sdiff_iff`, `mem_iUnion_iff`, `mem_sUnion_iff`).
  The name differences remain outside this comparison. Working notes Q584. See SET-008 for the internal interface.

## SET-004 — Set-builder by a named predicate, and a library of predicates

- **Status:** planned (the user, 11 December 2026: "I do want to add a
  todo for the set comprehension by predicate and not predicates applied
  and develop a library of preds to do things with"). Nothing is written
  and no design exists.
- **Scope (Claude's reading, confirmed by the user on 11 December 2026:
  "Yes, that's it"):**
  - a set formed from a predicate passed whole, `setOf P` for
    `P : X → Prop`, beside today's set-builder, where the predicate is
    applied to a bound variable, `{x | P x}`;
  - a library of predicates on the elements of a type, with operations on
    them, so that a set is built and reasoned about through its predicate.
- **Where it came from:** the duality questions of 11 December 2026: the
  comparison passed in as a curried function `r : X → X → Prop`, and bounds
  defined once for `r` (working notes,
  [Q200 to Q204](Aim/Topology/Topology/NOTES.md)).
- **What exists:**
  - `setOf` and the set-builder notation, which expands to
    `setOf fun x => …`, are in
    [TypedSet.lean](Aim/SetTheory/Constructions/TypedSet/TypedSet.lean),
    with the comprehension law `Set.mem_setOf_iff`;
  - [Predicates.lean](Aim/SetTheory/Predicates.lean) holds predicates of
    sets (`Nonempty`, `Disjoint`, `Overlaps`), not predicates of elements.
- **Not decided:**
  - what "not predicates applied" rules out, and whether existing
    definitions change form;
  - which predicates and which operations the library holds, and their
    names;
  - the folder and the file names;
  - who writes the statements.
- **Constraint:** the set rule of [AGENTS.md](AGENTS.md): only
  `Constructions/TypedSet/TypedSet.lean` may use the fact that a set is a
  predicate, and proofs cite the membership lemmas. Other subjects import
  the interface files, not `Constructions/`.
- **Completion condition:** the design is agreed with the user and
  recorded; the agreed definitions and theorems are in the project and
  proved; `lake build` succeeds and `python scripts/check_conventions.py`
  passes.

## SET-005 — `Relation.lean`: rework the lines that close by unfolding

- **Status:** done.
- **Evidence:** [Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean) builds
  for arbitrary set models without `sorry`. A copy with the local
  irreducibility attribute below compiled via `lake env lean --stdin`.
  The full build and `python scripts/check_conventions.py` passed.

<details>
<summary>Original audit and acceptance check</summary>

- **Scope:** in
  [Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), every proof
  compiles, and ten theorems have lines that close because Lean looks
  inside a definition instead of through a cited membership lemma. Rework
  those lines so that each cites its lemma, as the rule on sets in
  `AGENTS.md` asks. The lines, as numbered on 12 December 2026:
  - `mem_domain_iff` 34 and 38, `mem_range_iff` 49 and 53,
    `mem_converse_iff` 240: `Set.mem_setOf_iff`;
  - `subset_domain_prod_range` 60 (`Set.subset_def`), 64
    (`Set.mem_prod_iff`), 66 and 68 (`Set.mem_setOf_iff`);
  - `subset_prod_iff` 108: `Set.subset_def`;
  - `domain_union` 134 and 138: `mem_domain_iff`;
  - `domain_inter_subset` 152: `Set.mem_inter_iff`;
  - `domain_converse` 263 and 268: `mem_converse_iff`;
  - `converse_union` 290: `Set.mem_union_iff`;
  - `range_eq_image_univ` 332, 333 and 338: `mem_range_iff`,
    `mem_image_iff`;
  - `domain_eq_preimage_univ` 349, 350 and 357: `mem_domain_iff`,
    `mem_preimage_iff`;
  - `preimage_eq_image_converse` 372 and 377: `mem_preimage_iff`,
    `mem_converse_iff`.
- **Completion condition:** a copy of the file with this line added after
  `universe u v` compiles with no error:
  `attribute [local irreducible] Set.Mem setOf Set.union Set.inter Set.diff Set.prod Set.Subset Set.univ domain range converse image preimage`.
  The project file itself still builds with no `sorry`, and
  `python scripts/check_conventions.py` passes.
- **Evidence for the list:** that locked copy, compiled in scratch on
  12 December 2026, fails at exactly these lines. Lines 66 and 68 were
  hidden behind the failure at line 64 and are from reading. The table and
  the method are in the working notes,
  [Q230](Aim/Topology/Topology/NOTES.md).
- **One worked example:** `preimage_eq_image_converse`, shown to the user
  in the conversation and recorded in the working notes,
  [Q231](Aim/Topology/Topology/NOTES.md). It is not in the project file.
- **Not decided:** who writes the rework. Under the coach role the learner
  writes the Lean under `Aim/` unless he asks otherwise in words. Whether
  the locked-copy check becomes a script is also not decided.
- **Not in scope:** other files. No other file has been checked this way.

</details>

## SET-006 — Certified functions and mappings

- **Status:** done for the agreed representation. The
  [function interface](Aim/Relations/Functions/Interface/Function.lean)
  stores the graph, a named certificate, an evaluator and their agreement.
  Source and target are parameters. `toCorrespondence` recovers the triple.
  [Mapping](Aim/Relations/Mappings/Interface/Mapping.lean)
  abbreviates the same type. Ordinary Lean arrows remain available.
- **Completion condition:** provide conversions for native arrows, member
  types, graphs, correspondence triples and certified evaluators. Check
  execution and round-trip statements in Lean. Record the design in
  [relations and functions](architecture/relations-functions-maps.md#level-3-maps).
- **Evidence:** `lake build`, `python scripts/check_conventions.py` and
  [conversion checks](validation/lean/FunctionConversions.lean) pass.
  [Function exercises](Aim/Relations/Functions/Theorems/Function.lean) and
  [mapping exercises](Aim/Relations/Mappings/Theorems/Mapping.lean) remain
  open. The native constructor and composition are independent of those
  proofs. The graph-only constructor and inverse use unique choice.
  The checks also cover `ofMapsTo` and definitional equality of graphs
  under identity, composition, restriction and inverse.
- **Kernels.** [Graph operations](Aim/Relations/Graph/Interface/Graph.lean)
  define input restriction and the common-output kernel.
  [Property exercises](Aim/Relations/Relation/Theorems/Properties.lean)
  distinguish a tolerance on the domain from the equivalence obtained
  for a single-valued graph. Quotient constructions remain separate.
- **Involutions and pullbacks.** The [involution predicate](Aim/Relations/Functions/Interface/Involutive.lean)
  has no imports. Its [elementary laws](Aim/Relations/Functions/Theorems/Involutive.lean)
  precede the bijectivity exercise in the mapping layer. Set theory keeps
  [double complement](Aim/SetTheory/Theorems/Complement.lean) independent
  of Relations. Applications of the predicate include the
  [opposite law](Aim/Algebra/Operations/Theorems/OppositeLaw.lean) and
  [pullback of binary relations](Aim/Relations/Relation/Theorems/Pullback.lean).
  Certified functions and mappings share [involutions on sets](Aim/Relations/Functions/Theorems/Function.lean)
  and [pullbacks on their sources](Aim/Relations/Functions/Theorems/Pullback.lean).
  The [interface checks](validation/lean/FunctionPullbacks.lean) cover
  arbitrary endpoints. The new proofs remain exercises.
- **Earlier design:** the [parked prototype](Parked/FunctionsTranslationsConverse.patch)
  and [Q235–Q241](Aim/Topology/Topology/NOTES.md) record the alternative
  contract and implementation experiments.

## SET-011 — One central sequence, as a special case of `Function`

- **Status:** done (26 December 2026). Requested by the user: "We need to add
  Sequence as a Specialization of function in an appropriate place", then
  "Change their Sequence to our new sequence. Ensure our new sequence makes
  ful use of our function facilities" and, on moving the general files, "Yes.
  This is why I want Sequences centered as they keep popping up."
- **Completion condition:** one definition of a sequence, from the project's
  `Function`; analysis, metric spaces and divisibility use it; nothing below
  it needs it; everything compiles.
- **Evidence:** [Aim/Sequences](Aim/Sequences/SequencesAggregator.lean) and its
  [checks](validation/lean/Sequences.lean); `lake build`,
  `check_conventions.py`, `CheckSetModels.lean` and `compile_examples.sh` pass.
- **Decided by the user:** the two older definitions, both `N → X`, are
  replaced. This supersedes the two definitions of 14 December 2026 (ANA-001).
  The two Cauchy conditions stay separate, in analysis and in metric spaces.
- **Claude's choices, not decided by the user:** the folder; a sequence in a
  set `B`, with `Set.univ` for a whole type; the Cauchy conditions as
  predicates and not types; ordinary application `f x` for a `Function` with
  any target, where it was only for a whole type; the two new statements of
  [RecursiveSequences](Aim/Sequences/RecursiveSequences.lean), left open.
- **Rests on the open recursion theorem:** `ofRecursion`, `partialSum`,
  `partialProd` and what is stated with them.

## SET-007 — Discover set laws and specialized operations by namespace

- **Status:** done (20 December 2026).
- **Completion condition:** Ctrl+Space after `Set.`, `Class.`, `Collection.`
  and `Family.` exposes common set laws with the appropriate types and the
  specialized operations for each namespace. Existing exercises stay in place.
- **Evidence:** Checked completion through the Lean language server and
  tested rewriting with the [documented imports](architecture/set-interfaces.md#finding-a-lemma-in-the-editor).
  [Class](Aim/SetTheory/Class.lean), [Collection](Aim/SetTheory/Collection.lean)
  and [Family](Aim/SetTheory/Family.lean) reuse the set laws. The
  [indexed theorems](Aim/SetTheory/Theorems/Indexed.lean) also expose the
  collection and family laws under their own names.

## SET-008 — An internal set interface that every construction satisfies

- **Status:** done (21 December 2026).
- **Completion condition:** `Set` uses the selected certificate, the typed
  implementation is the default, and the same operations and theorems are
  available for ZFC subsets, collections and products in a section.
  Existing learner exercises remain open.
- **Evidence:** [SetModel](Aim/SetTheory/SetModel.lean), [Set](Aim/SetTheory/Set.lean),
  [typed certificate](Aim/SetTheory/Constructions/TypedSet/Satisfies/SetInterface.lean),
  [ZFC certificate](Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean),
  [switch tests](tests/SetModel.lean) and [architecture](architecture/set-interfaces.md).
  The project builds and all 26 test files compile. SET-003 covers Mathlib.
  A compiled dependency check found no reference to the typed selector
  in the common operations or theorems. The ZFC base, power and product
  certificates have no dependency on `sorryAx`.
- **Consumer integration:** [consumer tests](tests/SetModelConsumers.lean)
  cover the selected models in induction, Peano triples, natural numbers,
  algebra, geometry, topology, metric spaces and analysis. CI runs the
  [compiled dependency audit](scripts/CheckSetModels.lean). The only direct
  use of the typed selector outside its construction in the import graph
  of `Aim` is [MetaSet](Aim/MetaLanguage/Set.lean), by design.
- **Decision:** the user approved the selector design. The section switch
  uses `open scoped Aim.ZFCSet` with `Set (ZFCSet.Members A)`. SET-009
  records the model theory follow-up.

<details>
<summary>Earlier design discussion, superseded by the implementation above</summary>

- **Original request** (the user, 21 December 2026, on finding that nothing
  consumes the typed set's certificate: "We are using a concrete set
  instead of a set interface. It makes the whole proving satisfaction
  worthless. We should fix that"). The design is not settled and nothing
  is written under `Aim/`.
- **Scope, in the user's words (21 December 2026):** "Dont take the
  current SetInterface as gospel. The new external facing set interface
  will be identical to what we have. We then have an internal set
  interface that impls must satisfy". So: other subjects keep `Set X`, its
  operations and its theorem names unchanged; the typed set, `ZFCSet` and
  later NBG and TG each satisfy one internal contract; the set theorems
  that follow from that contract are proved from it, so the certificates
  are used. That the external surface is a drop-in for Mathlib's `Set` is
  SET-003, in the validation package.
- **Original proposed completion condition:** the
  internal contract is stated; the typed set and `ZFCSet` each have a
  proved instance; the set theorems that follow from the contract are
  proved from it once and reach `Aim.Set` through its instance, with the
  external names unchanged; [the design](architecture/set-interfaces.md)
  records the result.
- **Open.** The fields of the contract. A sketch with `∈`,
  extensionality, `∅`, separation and `∪` compiled in a scratch file with
  an instance for each construction (`tmp/SetLayers.lean`, ignored by
  git); the pair, `⋃₀`, `⋂₀` and `𝒫` are not in it. Where `univ`, `ᶜ` and
  the unions over an index type come from, since they need a set from an
  arbitrary predicate and `ZFCSet` has none. Whether to trial one theorem
  file before the rest. Who writes it.
- **The user on that point (21 December 2026):** "With to universes and
  zfc we will have tgsets that will have an axiom of universe that we use
  for the set interface." So the universal set, for an axiomatic
  construction, is to come from a universe of TG. Claude's reading, not
  confirmed (working notes Q585): for a universe `U`, the members of `U`
  are the elements and the subsets of `U` are the sets, with `univ` the
  set `U`; the instance compiled in scratch for the subsets of an
  arbitrary ZFC set, and nothing is written for `TGSet`, which has no
  axioms yet (SET-002).
- **The user, later that day:** "I have classes." So the project already
  has a second source of `univ` and `ᶜ` for an axiomatic construction:
  [Class.lean](Aim/SetTheory/Class.lean), where `Class V` is `Set V`,
  with `extension`, `IsRepresented` and `IsProper`. Checked in scratch
  (`tmp/ClassBridge.lean`): `Class ZFCSet` meets today's `SetInterface`
  through the typed instance, with nothing added, and `Class.extension`
  is one-to-one and carries the ZFC union to the class union. Open:
  whether the full contract for an axiomatic construction is met by its
  classes, by the subsets of a universe, or by both (working notes Q589).
- **The user on that choice (21 December 2026):** "we are operating in a
  model of set theory based on fol and models require the universe to be
  defined". So the universe is the universe of the model, the type
  `ZFCSet`, and its subsets are the classes. Checked in scratch
  (`tmp/ZFCStructure.lean`): `ZFCSet` with its membership is a term of
  the project's own `Language.Structure` with `Universe := ZFCSet`.
  Claude's reading, not confirmed: this settles the choice for classes,
  and the axiom of universes is not needed for the interface (working
  notes Q591).
- **The user's question (21 December 2026):** "since math itself is
  formalized on zfc does my external interface need those bits zfc cant
  provide? What math will we hit that requires absolute complement and
  universes?" Answer recorded in working notes Q592: the external `univ`
  and `ᶜ` are relative to the element type `X`, not absolute, and ZFC
  provides both for an ambient set `A` (the subsets of `A` meet today's
  `SetInterface`, `tmp/SetLayers.lean`). No subject in the project uses
  an absolute complement. Universes are met in category theory only, and
  Lean's levels serve there. Claude's reading, not confirmed: the
  external interface needs nothing ZFC lacks; the counterpart of a type
  `X` is a ZFC set `A`; classes and universes are outside the interface.
- **Decided (21 December 2026).** Asked "Do you agree that a type `X` in
  the interface corresponds to one ZFC set `A`, not to all of `ZFCSet`",
  the user answered "Yes, agreed". Recorded in
  [the design](architecture/set-interfaces.md#zfc-nbg-and-tg-later). It
  follows that the contract an implementation satisfies can be today's
  `SetInterface`: the typed set for each type, ZFC for each set. Still
  open: whether the set theorems are restated over the contract so that
  the certificates are used (the original complaint), with a trial on one
  file first or not; who writes the ZFC certificate into
  `Constructions/ZFCSet/Satisfies/SetInterface.lean`, whose module
  comment still says the question is not settled; and what "drop in"
  means for SET-003.
- **Scope of the interface, under discussion (21 December 2026).** The
  user: "Lets determine exactly what the generic set interface will be.
  It should have the index, collection, families, class as well as the
  algebraic laws. Anything else I am missing?" The inventory of the
  present surface and what the list leaves out is in working notes Q595.
  Claude's finding, not confirmed: the surface divides into what follows
  from the three fields over one space, and what joins two or three
  spaces (collection, power set, union over a set of indices, product),
  for which a construction owes one fact that `SetInterface` does not
  state. Nothing decided.
- **Decided (21 December 2026): the obligation is added.** Asked "Should
  the contract gain a power-space and product-space obligation, or stay
  with one space only?", the user answered "Add the obligation". The
  form is Claude's proposal and is not confirmed: no new class; a
  construction certifies `SetInterface` again with its sets as the
  elements (power space), and supplies `OrderedPairInterface` with
  `SetInterface` on the pairs (product space). Recorded in
  [the design](architecture/set-interfaces.md#zfc-nbg-and-tg-later) and
  working notes Q596. Compiled in the scratch file `tmp/SetPower.lean`
  for the typed set (all three) and for ZFC over a set (space and power
  space). Still open: the user's confirmation of the form; the ZFC
  product certificate, which needs the ordered pair theorem in ZFC; how
  `𝒫` finds its collection type when written generically.
- **Names, stated by the user (21 December 2026).** "The outward facing
  interface will be called Set. Inwardly We will have SetInterface with
  the minimum Sets have to provide to be able to prove the theorems Set
  uses. Opinions?" Claude's opinion is in working notes Q598: agreed;
  `Set X` has to remain the concrete typed set, because a ZFC space is a
  set and not a type; the minimum is the present three fields as long as
  `univ` and `ᶜ` stay; the outward lemma names are kept as citations of
  the generic theorems. Not confirmed by the user.
- **Prompt.** [Aim/SetTheory/CONTINUE.md](Aim/SetTheory/CONTINUE.md),
  written 21 December 2026 at the user's request, states what he wants,
  what is decided, Claude's unconfirmed findings and the open decisions,
  for starting a new session.
- **Context:** working notes Q580 to Q584 in
  [NOTES.md](Aim/Topology/Topology/NOTES.md). The design document still
  describes the layout of 29 November 2026 and is updated when this is
  settled.

</details>

## SET-009 — Connect SetModel to formal models of set theory

- **Status:** deferred.
- **Requested by the user (21 December 2026):** "We will need rework when
  we bring more of model theory online to have SetModel be an actual set model."
- **Revisit trigger:** model theory can express structures and satisfaction
  for the language and axioms of set theory.
- **Completion condition:** the [selector](Aim/SetTheory/SetModel.lean)
  is connected to a formal model with explicit satisfaction obligations,
  and the [design](architecture/set-interfaces.md#model-theory-follow-up)
  accounts for the difference between definable subsets and the current
  comprehension over all Lean predicates.

## SET-010 — Empty-set lemmas with explicit arguments

- **Status:** planned.
- **Scope:** Add two ways to reason about empty sets in
  [Membership.lean](Aim/SetTheory/Theorems/Membership.lean). Keep the existing
  implicit `Set.notMem_empty` so callers can still pass a membership proof directly.
  - `Set.notMem_empty_explicit (x : X) : x ∉ (∅ : Set X)` lets a learner
    write `have hnot := Set.notMem_empty_explicit x` before `contradiction`.
  - `Set.eq_empty_iff_forall_notMem (S : Set X) : S = ∅ ↔ ∀ x, x ∉ S`
    lets a learner turn an equality into a nonmembership statement or prove
    emptiness by ruling out every element.
- **Completion condition:** Both statements compile in `Aim.Set` with the
  indicated explicit arguments, and `Set.notMem_empty` retains its signature.

## CARD-001 — Finite sets, equinumerosity, counting and countable sets

- **Status:** active since 15 December 2026, when layer 0 was written
  (see "Layer 0 written" below). Design written 30 November 2026.
  Decisions 2, 3 and 5 are not settled, and layers 1 to 3 need explicit
  authorization.
- **Scope:** four layers. Finite and infinite sets, defined from sets alone.
  Equinumerosity and domination, with Cantor's theorem and
  Schröder–Bernstein. Counting with natural numbers and the pigeonhole
  principle. Countable and uncountable sets. Cardinal numbers as objects are
  outside the scope; they are ORD-001.
- **Completion condition:** the five decisions are settled with the user, and
  layers 0 to 3 are present, documented, and compile with their statements.
  Learner proofs may remain explicit stubs; statement coverage must not be
  reported as proof completion.
- **Design:** [cardinality](architecture/cardinality.md). Its core
  definitions were typechecked in a scratch file; no Lean file was added.
- **Dependencies:** layer 0 needs nothing that is missing. Layer 1 needs
  SET-001 stages 0 to 4. Layers 2 and 3 also need the order and addition on
  the natural numbers ([natural numbers](architecture/natural-numbers.md),
  scope items 2 and 3; the order is stage 1b, Landau's §3, which follows
  addition). The design lists the rest, including the results
  that need the axiom of choice.
- **Consumers:** finite chains in order theory
  ([order readings](Aim/OrderTheory/READINGS.MD)), finite subcovers in
  topology, and countability of the rationals and uncountability of a
  complete ordered field. Later, measure theory: see
  [what measure theory uses](architecture/cardinality.md#what-measure-theory-uses).
- **Next area (6 December 2026):** the user named cardinality and the
  ordinal numbers as the next area, as preparation for measure theory, and
  agreed to where each part goes. Layers 0 to 3 stay as designed: finite
  sets in `Aim/SetTheory`, the rest in `Aim/Cardinality`. Cardinal numbers
  as objects (layer 4) are placed with the ordinals, under ORD-001. This
  records the placement only: the status, the five open decisions and the
  dependencies above are unchanged, and no Lean file was added.
- **Layer 0 written (15 December 2026), at the user's word.** He asked
  for the definitions of finite, infinite, countable and uncountable;
  Claude recommended the design's layer 0 as it stands, and to the
  question of who writes the finite and infinite definitions and their
  first statements he answered "You write them".
  [Finite.lean](Aim/SetTheory/Finite.lean) defines `Set.Finite` (an
  inductive predicate with the two rules `Finite.empty` and
  `Finite.insert`, both `protected`) and `Set.Infinite`.
  [Theorems/Finite.lean](Aim/SetTheory/Theorems/Finite.lean) states 18
  theorems, all open, his to prove: `insert_empty_eq`, `finite_empty`,
  `finite_singleton`, `Finite.induction_on`, `Finite.union`,
  `Finite.subset`, `Finite.inter_of_left`, `Finite.inter_of_right`,
  `Finite.sdiff`, `finite_insert_iff`, `finite_union_iff`,
  `Finite.sUnion`, `not_infinite_iff`, `finite_or_infinite`,
  `Infinite.mono`, `Infinite.nonempty`, `Infinite.sdiff`,
  `infinite_union_iff`. Both files are in
  [SetTheoryAggregator.lean](Aim/SetTheory/SetTheoryAggregator.lean).
  Names are Mathlib's (looked up by `#check` in `validation/mathlib`),
  except that the four "if and only if" statements end in `_iff`.
  Evidence: all 18 proved in a scratch file against the project's
  `Finite.lean`, resting only on proved lemmas (`#print axioms` shows no
  `sorryAx`); `lake build` succeeds (256 jobs);
  `python scripts/check_conventions.py` PASS (280 files);
  `python scripts/proof_status.py` counts the file 0 of 18 and the
  project 664 proved, 629 open, 1293.
- **Decisions 1 and 4, acted on, 15 December 2026.** The file is written
  with the inductive definition (decision 1) in `Aim/SetTheory`
  (decision 4), as recommended. His word was "You write them" to that
  recommendation; he did not speak to either decision by name.
- **Not written:** countable and uncountable sets. Claude's
  recommendation of the same day (define "countable" by a sequence that
  lists the set, so that nothing parked under SET-001 is needed) is in
  the working notes, [Q363](Aim/Topology/Topology/NOTES.md), and is not
  decided. Also not written: finite sets under `image` and the power set
  (layer 1), finite chains, finite subcovers, the comparison with
  Mathlib's `Set.Finite` in `validation/mathlib`, tests under `tests/`,
  and flashcards.
- **State of the dependencies on 15 December 2026.** The order on the
  natural numbers, which the design lists as missing, is written and
  proved ([Ordering.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Ordering.lean)).
  `Relation.Injective`, `IsFunctionGraph`, `SurjectiveOn` and composition
  are still not written (parked under SET-001), so layer 1 as designed
  still waits.

## CARD-002 — Uncountable collections of countable sets and their unions

- **Status** — planned for layer 3 of CARD-001, when we study countability.
- **Scope** — Prove how an uncountable collection of countable sets can
  have either a countable or an uncountable union. Start with the power
  set of a countably infinite set and reuse
  [`sUnion_powerset`](Aim/SetTheory/Theorems/Powerset.lean).
- **Completion condition** — The [layer 3 theorems and examples](architecture/cardinality.md#power-sets-and-unions)
  have Lean proofs and the relevant build passes. Record where countable
  choice is used.

## ORD-001 — Well-ordered sets, ordinals, and cardinal numbers as objects

- **Status:** planned (layout agreed with the user on 6 December 2026; no
  design of definitions or statements exists, and implementation needs
  explicit authorization).
- **Scope:** three parts. Well-ordered sets, initial segments and
  transfinite induction in `Aim/OrderTheory/WellOrder.lean`, with Zorn's
  lemma, the Hausdorff maximal principle and the well-ordering theorem in
  `Aim/OrderTheory`, marked as using choice. Ordinals as objects in a new
  sibling folder `Aim/Ordinals` with `Interface`, `Constructions` and
  `Theorems`: successor and limit ordinals, arithmetic, `ω₁`. Cardinal
  numbers as objects, the alephs and cardinal arithmetic, also in
  `Aim/Ordinals`, as initial ordinals; this is layer 4 of CARD-001.
- **Completion condition:** to be set with the design. The first step is a
  design file for the three parts, with its decisions settled with the
  user.
- **Layout and reasons:**
  [where ordinals and cardinal numbers go](architecture/cardinality.md#where-ordinals-and-cardinal-numbers-go).
- **Open in it.** A cardinal number as an initial ordinal is the recorded
  route; the alternative, a quotient of sets by equinumerosity, is noted
  there with its cost. Which construction of the ordinals comes first:
  order types of well-ordered sets on the typed set, or the von Neumann
  ordinals, which wait for SET-002. Whether transfinite recursion is proved
  from IND-001 or on its own. None is settled.
- **Dependencies:** a total order
  ([TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean)) and chains
  ([Chains.lean](Aim/OrderTheory/Chains.lean)), present as exercises, for
  the first part; the axiom of choice as a named statement
  ([Choice.lean](Aim/Logic/Choice.lean) is empty) for Zorn's lemma and the
  well-ordering theorem; CARD-001 layers 1 to 3 for countable ordinals,
  `ω₁` and the alephs; SET-002 for the von Neumann ordinals.
- **Consumers:** measure theory needs CARD-001 layers 0 to 3 and not this
  item, except for the Borel hierarchy, the number of Borel sets and
  counterexamples on `ω₁`. Zorn's lemma is also used by the comparability
  of any two sets under domination (CARD-001) and later by Hahn–Banach.
- **Constraint:** the rule of 4 December 2026 in NAT-001, no new
  statements until the proofs catch up, applies here.

## ORD-002 — Sets ordered by inclusion, closure systems and covers

- **Set model integration:** [inclusion](Aim/OrderTheory/Inclusion.lean)
  uses the selected model on `X`. Bounds on collections and
  [closure systems](Aim/OrderTheory/ClosureSystem.lean) also use the model
  on `Set X`, shared with [generated sets](Aim/Induction/GeneratedSet.lean).
  The [consumer tests](tests/SetModelConsumers.lean) exercise the ZFC
  selection. Existing exercises remain open.
- **Status:** active (the user, 10 December 2026: "Yes, both", to making
  the two order files right and adding the cover vocabulary as statements
  with holes).
- **Set aside (14 December 2026), by the user:** "I think i need more
  study before attacking the Closure and Chains. So I think we will move
  on to metric theory". The 29 open statements of
  [ClosureSystem.lean](Aim/OrderTheory/ClosureSystem.lean) and the 27 of
  [Chains.lean](Aim/OrderTheory/Chains.lean) wait. No statement is
  removed and the status of this item is not changed. **Revisit
  trigger:** he says the reading for closure systems and chains is done.
  The work now is ANA-001 (its entry of the same date).
- **Scope:** three files of statements for the learner, so that topology,
  metric spaces and later measure theory can speak of the smallest set with
  a property, of a generated set and of a cover without going back to
  elements.
  - [Inclusion.lean](Aim/OrderTheory/Inclusion.lean): the partial order
    `S ≤ T :⟺ S ⊆ T` on `Set X` (a global instance, as in Mathlib) and 24
    statements that read the vocabulary of
    [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean) for collections.
  - [ClosureSystem.lean](Aim/OrderTheory/ClosureSystem.lean):
    `Collection.IsClosureSystem`, `Collection.generate`,
    `IsClosureOperator` and 29 statements.
  - [Cover.lean](Aim/SetTheory/Cover.lean) and
    [Theorems/Cover.lean](Aim/SetTheory/Theorems/Cover.lean):
    `Collection.Covers` and 10 statements.
- **Completion condition:** every statement in the three theorem files is
  proved; so are the lemmas they cite in
  [Indexed.lean](Aim/SetTheory/Theorems/Indexed.lean) and
  [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean); `lake build` succeeds and
  `#print axioms` on the statements of the three files shows no `sorryAx`.
- **Progress (10 December 2026):** the statements are written and compile;
  both order files are in
  [OrderTheoryAggregator.lean](Aim/OrderTheory/OrderTheoryAggregator.lean)
  and the cover files in
  [SetTheoryAggregator.lean](Aim/SetTheory/SetTheoryAggregator.lean). Each
  statement was proved in a scratch file before it was written, so none is
  false as stated; those proofs were not kept. No statement is proved in the
  repository.
- **Not in scope, and not agreed:** Borel sets and the generated topology
  (each is one `generate`; they wait for their subjects); a monotone
  function between two orders, which nested intervals and nested balls need
  (added since: see the next point);
  finite subcovers, which need finite sets (CARD-001); the mirror half of a
  closure system (largest member inside a set, for the interior).
- **Monotone and antitone functions (14 December 2026), added at the user's
  request ("add monotone and antitone to order theory"):**
  [Monotone.lean](Aim/OrderTheory/Monotone.lean) defines `Monotone f` and
  `Antitone f` for `f : X → Y` over `[LE X] [LE Y]`, with the two
  definitions by name (`monotone_iff`, `antitone_iff`) as open proofs. It is
  in [OrderTheoryAggregator.lean](Aim/OrderTheory/OrderTheoryAggregator.lean).
  `lake build Aim.OrderTheory.OrderTheoryAggregator` succeeds and
  `python scripts/check_conventions.py` passes. Not added, and not agreed:
  the strict forms (now [ORD-008](#ord-008--strictly-increasing-maps-and-isomorphic-ordered-sets)),
  composition, the link to `IsMonotoneOperator`, and any
  statement on nested intervals. A nested-interval theorem over an
  order-complete preorder was compiled in scratch that day (working notes,
  Q301); it is not in the project.
- **Relation to other items:** LAT-001 stays deferred; this is the "on sets
  first" case it describes. Section 9 of `ClosureSystem.lean` states that
  `generatedSet` of IND-001 is one case of `generate`.
- **Context:** the working notes,
  [Q161 to Q164](Aim/Topology/Topology/NOTES.md).

## ORD-003 — `Max` and `Min` are declared for orders that are not total

- **Status:** planned (the user, 12 December 2026: "Add all three", after
  a pasted review of the repository). No decision on the fix.
- **The point:** [MinMax.lean](Aim/OrderTheory/MinMax.lean), lines 18 to
  22, declares `Max X` and `Min X` for any `[LE X] [LEDecidable X]`, by
  `if a ≤ b then b else a`. On an order that is not total the result need
  not be above both arguments. Checked in scratch on 12 December 2026:
  with equality as the order on a type with two elements,
  `max left right = left`, and `right ≤ max left right` is false.
- **What already holds:** every theorem about `max` and `min` in that file
  after `max_def` and `min_def` asks for `TotalOrder`. No false statement
  is proved.
- **Completion condition:** a decision recorded here, and the file brought
  in line with it. The candidate is to ask for `TotalOrder` in the two
  instances and in `max_def` and `min_def`; joins and meets for partial
  orders belong to LAT-001. `lake build` and
  `python scripts/check_conventions.py` pass.
- **Not decided:** whether to change the instances, and who writes it.
- **Context:** working notes, [Q246](Aim/Topology/Topology/NOTES.md).

## ORD-004 — `Aim/OrderTheory`: a partial move into `Orders/` and `Bounds/`

- **Status:** done (13 December 2026).
- **Requested by the user (13 December 2026):** "We need to reorg it a bit.
  the main directory became a collect all", then "Lets consider a partial
  cleanup. Make a folder for Orders/ -w- PreOrder, PartialOrder, TotalOrder
  and Bounds/ Bounds, Completeness. The other ones seem more sensitive and
  not something to be trifled with".
- **Scope:** five files moved with `git mv`, contents unchanged apart from
  `import` lines and comments that name a path:
  - [Orders/Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean),
    [Orders/PartialOrder.lean](Aim/OrderTheory/Orders/PartialOrder.lean),
    [Orders/TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean);
  - [Bounds/Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean),
    [Bounds/Completeness.lean](Aim/OrderTheory/Bounds/Completeness.lean).
  The module names are now `Aim.OrderTheory.Orders.…` and
  `Aim.OrderTheory.Bounds.…`. Namespaces are unchanged.
- **Completion condition:** the five files are in the two folders, every
  `import` and every path reference in the tracked files points at the new
  place, and the project builds.
- **Evidence:** `lake build` completes (228 jobs);
  `python scripts/check_conventions.py` passes (250 files);
  `python scripts/proof_status.py` gives the same total of 939 statements;
  the seven test files that reach these modules compile with no error;
  the card generator `flashcards/content/sets-order/generate.py`, which
  checks each named declaration against its file, runs (468 cards).
  References rewritten in 41 files, among them this file, `README.md`,
  three files under `architecture/`, `Aim/Common/conventions.json` and the
  flashcard content.
- **Left where they were, by his word:** `OrderRelations`, `OrderDual`,
  `Comparability`, `MinMax`, `MinMaxComparisons`, `Between`, `Chains`,
  `SetOrder`, `Intervals`, `Inclusion`, `ClosureSystem`. The two other
  groups proposed (maximum and minimum; orders on sets) are not agreed.
- **Not changed:** the working notes
  [NOTES.md](Aim/Topology/Topology/NOTES.md). Its earlier entries name the
  old paths, as they were on the day.

## ORD-005 — The comparison tables: the order lemmas in one place

- **Status:** done (16 December 2026).
- **Requested by the user (16 December 2026):** "Can we generate 1 theorem
  in Order that relates the various combinations of <, >,<=, >=, eq and
  neq? Collect the order relation lemmas in one place. Regardless of op."
  Then, of the form with one named line per statement and of a second
  table for "strict dominates regular", to the names `Comparisons` and
  `ComparisonChains`: "Yes, both".
- **Scope:** one new file,
  [Orders/Comparisons.lean](Aim/OrderTheory/Orders/Comparisons.lean).
  - `Comparisons a b`, a structure in `Prop` of twelve lines, and
    `comparisons : [TotalOrder F] → Comparisons a b`.
  - `ComparisonChains a b c`, eight lines, and
    `comparisonChains : [Preorder F] → ComparisonChains a b c`.
  Each line has the name of the lemma that proves it and cites that
  lemma. A table adds no mathematics. No other file's lemma was changed;
  the file is added to
  [OrderTheoryAggregator.lean](Aim/OrderTheory/OrderTheoryAggregator.lean).
- **Why "comparison":** `≤` is a relation on the type; `a ≤ b` is a
  statement about two elements. The project's word for the second is
  "comparison" (`OrderRelations.lean`, `MinMaxComparisons.lean`). His
  point: "these are relations on the elements of the set, not relations
  over the set itself".
- **Completion condition:** both theorems are in the file with no
  `sorry`; a test reads a line by its name in a total order, in an
  ordered field and in a preorder; the build, the tests and the
  conventions check pass.
- **Evidence (16 December 2026):** `lake build` succeeds (283 jobs);
  [tests/Comparisons.lean](tests/Comparisons.lean) and the other 21 test
  files and the flashcard examples compile with no error;
  `python scripts/check_conventions.py` passes (312 files). `#laws`:
  `comparisonChains` rests on 2 laws (`le_trans`,
  `lt_iff_le_not_le`) and no open proof; `comparisons`
  rests on one open proof, `ne_iff_lt_or_gt` in
  [Orders/TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean),
  which is the learner's hole and is cited, not proved, by the table.
- **Left open, not part of this item:** the word "chain" also names a
  totally ordered subset in
  [Chains.lean](Aim/OrderTheory/Chains.lean); `ComparisonChains` is the
  name he approved. Notes Q457 to Q460.

## ORD-006 — Neighbours, length and width, principal ideals and filters, and the Hasse diagram

- **Status:** deferred (the user, 16 December 2026: "We will need to build
  these at some point in the future. So Add them to the todo list."). He
  met them in formal concept analysis. Nothing is built for this item.
- **State on 16 December 2026:**
  - the neighbour relation exists once, for the lattice work:
    `IsLowerNeighbour x y` (`x < y` and no `z` with `x < z < y`), in a
    file that was parked the same day (FCA-001):
    [Parked/FormalConceptAnalysis/CompleteLattice.lean](Parked/FormalConceptAnalysis/CompleteLattice.lean).
    So nothing under `Aim/` defines a neighbour;
  - `DenselyOrdered` in [Between.lean](Aim/OrderTheory/Between.lean);
  - `IsChain` and `IsAntichain` in [Chains.lean](Aim/OrderTheory/Chains.lean);
  - `Iic`, `Ici` and `Icc` in [Intervals.lean](Aim/OrderTheory/Intervals.lean).
  Not written: the length and the width of an ordered set, the names
  "principal ideal" and "principal filter", "reached by neighbour steps"
  (the reflexive and transitive closure of a relation), and the diagram.
- **Scope:**
  - the neighbour relation as a notion of order theory, lower and upper,
    with: an order is dense exactly when no two elements are neighbours;
    `b` is the upper neighbour of `a` exactly when `a < b` and `Icc a b`
    has only `a` and `b`;
  - the length of an ordered set (the longest chain, less one) and its
    width (the largest antichain);
  - the principal ideal and the principal filter of an element, as names
    for `Iic a` and `Ici a`, and the interval as their intersection;
  - the Hasse diagram: the graph whose arrows are the neighbour pairs,
    and the statement that in a finite order `a ≤ b` exactly when `b` is
    reached from `a` by neighbour steps.
- **How the diagram is written in Lean (a sketch, compiled):**
  [architecture/sketches/Hasse.lean](architecture/sketches/Hasse.lean).
  Vertices are an inductive type; arrows are an inductive relation, one
  constructor per arrow; "reached" is an inductive relation for any
  arrows. A node that holds its children does not fit: an inductive
  value is a tree, and a diagram shares vertices.
- **Completion condition:** each notion of the scope is defined under
  `Aim/OrderTheory` with its statements; the two "exactly when"
  statements about neighbours and the statement about a finite order are
  stated; and a file under `tests/` builds the diamond of the sketch and
  reads its length and width.
- **Revisit trigger:** the formal concept analysis work needs the diagram
  of a concept lattice, or a statement needs the length or the width of
  an ordered set; or at his word. (The trigger is Claude's suggestion;
  his words were "at some point in the future".)
- **Dependencies:** a notion of finite set for the length, the width and
  the statement about a finite order (CARD-001). LAT-001 is where
  `IsLowerNeighbour` was; it is parked under FCA-001.
- **Context:** notes Q461 and Q462.

## ORD-007 — A `Duality` tactic for ordered sets

- **Status:** planned.
- **Scope:** Let a learner invoke an established order theorem in the
  [dual order](Aim/OrderTheory/OrderDual.lean) with `by Duality`. Keep the
  rule names central and resolve them in the current proof environment.
  Preserve the direct proofs in [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean)
  and the explicit `(X := OrderDual X)` method described in BND-001.
- **Completion condition:** Lean examples verify dual pairs such as upper
  and lower bounds, greatest and least elements, and suprema and infima.
  The tactic must exclude the current declaration, respect the available
  order assumptions and report when no applicable dual theorem is available.

## ORD-008 — Strictly increasing maps and isomorphic ordered sets

- **Status:** planned; the design is open (the user, 27 December 2026: "Add
  these to the TODO", then "Lets think about them a bit more"). Nothing is
  to be written in Lean before the decisions below are made.
- **Scope:** what a pasted paragraph on maps between posets has and
  [Monotone.lean](Aim/OrderTheory/Monotone.lean) has not. The paragraph's
  order-preserving map is `Monotone`, which is there.
  1. A strictly increasing map: `a < b → f a < f b`. Mathlib: `StrictMono`.
  2. Isomorphic ordered sets. Mathlib: `OrderIso`.
  3. A monotone injective map is strictly increasing. Mathlib:
     `Monotone.strictMono_of_injective`.
  4. A strictly increasing map is monotone. Mathlib: `StrictMono.monotone`.
  5. A strictly increasing map on a totally ordered set is injective.
     Mathlib: `StrictMono.injective`.
- **Open decisions.**
  1. *What "injective" and "bijective" are for a Lean function `f : X → Y`.*
     The project has them for a graph and for its own
     [Function](Aim/Relations/Functions/Interface/Function.lean), not for a
     Lean function, and it has no equivalence of types.
  2. *The definition of isomorphic.* The paragraph's (an order-preserving
     bijection) is too weak for posets that are not totally ordered. The
     candidates: a bijection with `f a ≤ f b ↔ a ≤ b`; or a monotone map
     with a monotone inverse. A theorem should say the two agree.
  3. *The form of an isomorphism:* a property of a map, a structure that
     holds the map and its inverse, or a statement about two ordered sets.
  4. *Whether an order embedding (`f a ≤ f b ↔ a ≤ b`) is defined on its
     own.*
  5. *Whether the falling forms come too* (Mathlib: `StrictAnti`).
  6. *Where it goes:* `Monotone.lean`, or a file for each notion.
- **Weakest structure for the three statements** (to be checked when they
  are written): 3 needs a preorder on the domain and a partial order on the
  target; 4 a partial order on the domain and a preorder on the target; 5 a
  total order on the domain and a preorder on the target.
- **Related:** [ORD-002](#ord-002--sets-ordered-by-inclusion-closure-systems-and-covers),
  which added `Monotone.lean` and left the strict forms "not agreed";
  BND-001, which puts order isomorphisms "later, by his word";
  [ALG-004](#alg-004--the-inverse-at-zero-and-what-an-isomorphism-of-fields-must-preserve)
  and [ALG-012](#alg-012--an-ordered-field-by--by--and-by-its-positive-elements).
- **Completion condition:** the open decisions are recorded as made; the
  two definitions and the three statements are in the project and exported
  by [OrderTheoryAggregator.lean](Aim/OrderTheory/OrderTheoryAggregator.lean);
  `lake build` succeeds and `python scripts/check_conventions.py` passes.
  The proofs are learner exercises.
- **Context:** the working notes, Q659 and Q660.

## ORD-009 — Directed sets

- **Status:** active (1 January 2027, the user: "add DirectedSets/ under
  OrderTheory with the boiler plate then I can start adding as i get to
  things"). Nothing is defined. The user writes the Lean.
- **Scope:** directed sets, as he reaches them in his reading (Beardon,
  *Limits: A New Approach to Real Analysis*, which is not in the library
  index). Where nets go is not decided (note Q686). The words "eventually"
  and "frequently" are TOPO-002.
- **State on 1 January 2027:** the folder
  [Aim/OrderTheory/DirectedSets/](Aim/OrderTheory/DirectedSets/DirectedSetsAggregator.lean)
  with its aggregator and two placeholder files,
  [Interface/DirectedSet.lean](Aim/OrderTheory/DirectedSets/Interface/DirectedSet.lean)
  and [Theorems/DirectedSet.lean](Aim/OrderTheory/DirectedSets/Theorems/DirectedSet.lean).
  No declarations. The interface file records the definitions read in
  Bourbaki and Kelley, and what the first declaration needs.
- **Completion condition:** to be set when the first definitions are
  written.
- **Context:** the working notes, Q685 to Q687.

## BND-001 — The algebra of bounds and extrema, proved directly

- **Status:** active since 15 December 2026, when the first statements
  were written (see "First statements" below). Planned by the user,
  11 December 2026: ("There is a lot of
  theorems like that that needs to go in. Its the algebra of extreme", and
  "I think most of the bounding theorems should stay. Just not in order
  theory maybe analysis/bounds or something. Bound algebra... etc").
  On 11 December nothing was written.
- **Next in the order of work (14 December 2026), by the user:** the
  arithmetic part of this item (the 35 analysis items) is the first of
  four stages he named that day; see "Order of work (14 December 2026,
  later)" under ANA-001. The status stays `planned` until a statement is
  written.
- **File for the arithmetic part (15 December 2026), at the user's
  word:** [BoundsAlgebra.lean](Aim/Analysis/RealLine/Bounds/BoundsAlgebra.lean).
- **First statements (15 December 2026), at the user's word** ("Lets add
  sup and inf approximation / characterization"): Bartle 2.3.3 and 2.3.4,
  page 38, read in the library. Six statements, all open, his to prove.
  In [Bounds.lean](Aim/Analysis/RealLine/Bounds/Bounds.lean), using the
  order only: `isSup_iff_forall_lt_exists_mem_gt` (2.3.3) and
  `isInf_iff_forall_gt_exists_mem_lt`. In `BoundsAlgebra.lean`, the ε
  form (2.3.4): `IsSup.exists_mem_sub_lt`, `IsInf.exists_mem_lt_add`
  (one way), `isSup_iff_forall_pos_exists_mem_sub_lt`,
  `isInf_iff_forall_pos_exists_mem_lt_add` (two ways). The book's
  "nonempty" is not used and is left out; the book's "an upper bound
  `u`" is the first half of the right side. All six were proved in
  scratch before the `sorry` was put in. The two order forms rest on
  nothing open. The four ε forms rest on `sub_lt_iff_lt_add` and
  `sub_pos` (open, `Subtraction.lean`) and on `lt_add_of_pos_right`,
  whose own proof rests on something open; the identity they need,
  `add_sub_cancel` (until that day `sub_add_cancel_left`), is proved.
  Evidence: `lake build
  Aim.Analysis.AnalysisAggregator` (85 jobs), `check_conventions.py`
  PASS (262 files); `proof_status.py` counts `Bounds.lean` 2 of 4 and
  `BoundsAlgebra.lean` 0 of 4. Not written: the one-way order form for
  the infimum in order theory, the mirror of
  `exists_mem_gt_of_lt_isLUB`. Notes Q341.
- **Subtraction filled in (15 December 2026), at the user's word**
  ("Yes, rename"; "Let's get the rest of the subtraction lemmas in even
  the <=. That way we resolve all arithmetic soon"). Renamed to
  Mathlib's names: `sub_add_cancel_right` to `sub_add_cancel` and
  `sub_add_cancel_left` to `add_sub_cancel`, in
  [Operation.lean](Aim/Algebra/Theorems/Operation.lean) and every use;
  the flashcards show the new names and keep their card ids. Stated,
  all open, his to prove: 22 order lemmas in
  [Subtraction.lean](Aim/Algebra/Arithmetic/Subtraction/Order.lean)
  (now 31) and 17 identities in `Operation.lean` (now 54 of 71). Each
  statement is Mathlib's. The 22 are numbers 89 to 110 of
  [WORK_ORDER.md](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md).
  Evidence: a copy of `Subtraction.lean` without his unfinished line
  compiles, and six dependent files compile against it;
  `check_conventions.py` PASS (262 files); the flashcard validator
  PASS. **Not verified by a full `lake build`:** it stops at
  `Subtraction.lean` 22:8, his line `rw [sub_pos] at h` in
  `sub_nonneg`, and every file that imports `Subtraction.lean` waits on
  it. Notes Q345, Q346. **Seen afterwards (01:31, 15 December), not
  Claude's work in this session:** `Subtraction.lean` rewritten with a
  tactic `aim_sub_order` and a new `Aim/Common/AimRing.lean`; no
  `sorry` left in it, and 21 of its 31 lemmas fail to compile. Left as
  found.
- **Subtraction proofs verified (15 December 2026).** The targeted Lake build
  succeeds. Lean reports only `propext` for each of the 31 subtraction lemmas,
  including the strict inequalities. See [the proofs](Aim/Algebra/Arithmetic/Subtraction/Order.lean).
- **Elementary algebra moves (15 December 2026).** The [ordered-field modules](Aim/Algebra/Theorems/OrderedField/OrderedFieldAggregator.lean) group theorems and rules by operation. [Lean examples](tests/PlainAlgebra.lean) cover expansion and factoring, collecting terms, isolating a variable, absolute values, signed comparisons and clearing denominators.
- **The project's own tactics moved to their own file (15 December
  2026), at the user's word.** The arithmetic tactics and `help?` are
  in [AimTactic.lean](Aim/Common/AimTactic.lean);
  [Tactics.lean](Aim/Common/Tactics.lean) keeps the copies from Mathlib
  and `contrapositive`, which the formalization flashcards import from
  there. Text moved unchanged. Evidence: `lake build` succeeds (253
  jobs), the three test files compile, `check_conventions.py` PASS (277
  files). **Reviewed (Notes Q353) and four defects fixed (Notes Q354),
  at the user's word:** `aim_sub_order` tries every comparison in the
  context; `aim_order` proves chains of any length; `add_both_sides`
  cancels a term wherever it stands; numerals are known positive in an
  ordered field
  ([NumeralRules.lean](Aim/Algebra/Arithmetic/Multiplication/NumeralRules.lean),
  resting on the open `zero_lt_one` and `add_pos`). Evidence: `lake
  build` succeeds (254 jobs), [PlainAlgebra.lean](tests/PlainAlgebra.lean)
  compiles with 32 new examples. **Left as they are:** subtraction is
  shown as `+ -`; `help?` looks at the right operand only; a goal that
  needs two hypotheses added together is beyond `aim_sub_order`.
  **CI (Notes Q356):** the `build` job of
  [lean-build.yml](.github/workflows/lean-build.yml) now runs `lake env
  lean tests/PlainAlgebra.lean` after `lake build`. The command exits 0
  here; it has not run on GitHub, because nothing is pushed.
  Since 26 December 2026 (Notes Q619) the job runs
  [compile_examples.sh](scripts/compile_examples.sh), which compiles every
  file under `tests/` and `validation/lean/`.
  **`help?` no longer offers a solver (15 December 2026, Notes Q379),**
  after the user met `aim_sub_order`, "This closes the goal", in his
  own exercise `sub_nonneg`. It suggests single steps only, and in a
  file that imports no `Rules.lean` file it says it has no moves there.
  Evidence: `lake build` succeeds (276 jobs),
  [PlainAlgebra.lean](tests/PlainAlgebra.lean) compiles with one new
  guarded example, `check_conventions.py` PASS (301 files).
- **Subtraction proofs given back (15 December 2026), at the user's
  word** ("when I had the tactic created it got accidently completed.
  Could you sorry those inadvertent compl3tions"). The tactic work had
  filled in all 31 proofs of
  [Subtraction.lean](Aim/Algebra/Arithmetic/Subtraction/Order.lean)
  (29 by `aim_sub_order`, 2 by `calc`); none was the user's. Each is
  `sorry` again, his to prove; the statements, the tactic and
  `Subtraction/Rules.lean` are unchanged. The tactic proofs remain in
  commit `4ac71b3`. Evidence: `lake build` succeeds (252 jobs), the
  three test files compile, `check_conventions.py` PASS;
  `proof_status.py` gives the file 0 of 31. Notes Q352.
- **The other operations filled in (15 December 2026), at the user's
  word** ("we should check the other operations as well. Just pull the
  bandaid off in one shot"). All 255 public lemmas under
  `Aim/Algebra/Theorems/` compared with Mathlib v4.32.1 by `#check`,
  and about 450 Mathlib names looked up (a list written from memory,
  not a crawl). Stated, all open: 222 lemmas with Mathlib's statements,
  in `Addition/AdditionSigns.lean` (28), `Subtraction/Negation.lean`
  (18), `Multiplication/Multiplication.lean` (6),
  `Multiplication/Signs.lean` (25), `Division/Inverse.lean` (24),
  `Division/Division.lean` (25), `Division/Halves.lean` (8),
  `AbsoluteValue/AbsoluteValue.lean` (27), all under
  `Aim/Algebra/Theorems/OrderedField/`, and
  [Field.lean](Aim/Algebra/Theorems/Field.lean) (46) and
  [Operation.lean](Aim/Algebra/Theorems/Operation.lean) (15). Evidence:
  each proved from Mathlib's lemma of the same name in a scratch file;
  `lake build` of the algebra, analysis and metric-space aggregators
  succeeds (124 jobs); the three test files compile;
  `check_conventions.py` PASS (276 files); flashcard validator PASS.
  Names listed in
  [WORK_ORDER.md](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md).
  Notes Q347.
- **Decided 15 December 2026: `0⁻¹` keeps no value.** `Field` asks
  `a * a⁻¹ = 1` of the nonzero elements only; Mathlib's field also has
  `0⁻¹ = 0`, and 42 of its statements cannot be proved here as written
  (list in Notes Q347). At the user's word ("Yes, state them") the
  field stays as it is and the ones analysis will use are stated with
  the inverted elements nonzero. Stated, all open: 14 lemmas, 10 in
  [Field.lean](Aim/Algebra/Theorems/Field.lean) (`inv_inv`, `mul_inv`,
  `div_div`, `div_mul_div_comm` and six more), 2 in
  `OrderedField/Division/Division.lean` (`div_le_div_of_pos_right`,
  `one_div_pos_of_pos`), 2 in
  `OrderedField/AbsoluteValue/AbsoluteValue.lean` (`abs_inv`,
  `abs_div`). Evidence: each proved from Mathlib's lemma in a scratch
  file; `lake build` of the algebra, analysis and metric-space
  aggregators succeeds (124 jobs); the three test files compile;
  `check_conventions.py` PASS (276 files). The other 28 are not stated;
  state one when a proof asks for it. Notes Q349, Q350.
- **Decided 15 December 2026: an arithmetic name that differs from
  Mathlib's is changed**, at the user's word ("If we have arithmetic
  names that differ from mathlib we should change them"). Renamed: 20
  lemmas whose statement is Mathlib's and whose Mathlib name has no
  prime, among them `neg_add` to `neg_add_cancel`, `abs_le_iff` to
  `abs_le`, `inv_mul_cancel` to `inv_mul_cancel₀` (table in Notes
  Q357). Evidence: each new name proves the project's statement in a
  scratch file over Mathlib; `lake build` succeeds (254 jobs); all 17
  files under `tests/` compile; `check_conventions.py` PASS (278
  files); flashcard validator PASS. Counts unchanged: 664 proved, 611
  open, 1275.
- **Renamed 15 December 2026, at the user's word** ("Proceed and get
  get the rename done"): 14 more lemmas (Notes Q365). Ten take
  Mathlib's primed name (`mul_left_inj'`, `div_left_inj'`,
  `le_sub_iff_add_le'` and its three fellows, `le_div_iff₀'` and its
  three fellows). `add_le_add_right` and `add_le_add_left` swap, and so
  do `add_lt_add_right` and `add_lt_add_left`, as in the pinned Mathlib,
  for the ordered field and for the natural numbers. The rule "no
  primes" in `conventions.json` has an exception for these. The cards,
  six documents, the validation file and
  `output/pdf/ordered_field_reference.tex` (both batches) follow.
  Evidence: `lake build` succeeds (256 jobs); all 17 files under
  `tests/` compile; `lake build` in `validation/mathlib` succeeds (445
  jobs); `check_conventions.py` PASS (280 files); flashcard validator
  PASS. Not committed.
- **Left as they are, by Claude's choice, open to the user** (Notes
  Q365): the 5 inverse-law class fields (`IsAddNeg.add_neg` and the
  like) and `IsAddLEAddRight.add_le_add_right`, which are fields of
  project classes; `mul_self_pos`, `div_nonneg`, `abs_sub_lt_iff`,
  `inv_unique`, whose statements differ from Mathlib's; the 4 that
  Mathlib states from the other side; the 6 proved copies in the
  `Rules.lean` files.
- **Flashcard deck brought to the new names (15 December 2026), at the
  user's word** ("fix this and cards"). In
  [the ordered-fields deck](flashcards/content/ordered-fields/manifest.json)
  the `declaration` of each card, the name on its front and its tags
  now carry Mathlib's names: 152 lines in `stage-06.json`,
  `stage-08.json`, `manifest.json` and `coverage.json`. **The card
  identifiers were not changed**, because the review history in the
  browser is stored under them; `aim.orderedfields.06.lean-neg_add` is
  now the card for `neg_add_cancel`. Evidence: `validate.py` PASS (385
  cards); the 25 node tests and `test_static.py` pass;
  `build_curriculum.py` leaves `curriculum.json` unchanged. Not
  deployed to the site. Notes Q358.
- **Fixed 15 December 2026: the Mathlib validation build.** `lake
  build` in `validation/mathlib` had stopped with "`pushAttr` has
  already been used" on the last three pushes to `main`: the copy of
  `push_neg` in [Tactics.lean](Aim/Common/Tactics.lean) registered its
  attribute under Mathlib's own name. The copy's attribute is now
  `aimPushAttr`; it is still written `@[push]`. Evidence: `lake build`
  succeeds (254 jobs); `lake build` in `validation/mathlib` succeeds
  (445 jobs); all 17 files under `tests/` compile. Not yet run on
  GitHub, because nothing is pushed. Notes Q358.
- **File layout proposed (15 December 2026), not decided**, asked for by
  the user ("Let's plan this. We can have a file for TSets ...,
  Algebra/Linearity ..., existence and uniqueness, anything else"). In
  `Aim/OrderTheory/Bounds/`: the existing two files, a new
  `BoundsSets.lean` (subset, union, intersection, difference,
  complement, indexed family and collection, comparison, carrying) and a
  new `RelativeBounds.lean`. In `Aim/Analysis/RealLine/Bounds/`:
  `Bounds.lean`, `BoundsEpsilon.lean` (ε forms, `abs x ≤ M`),
  `SetArithmetic.lean` (the sets `S + c`, `c S`, `-S`, `S + T` and the
  rest, with membership lemmas), `BoundsLinear.lean` (translation,
  dilation, reflection, sums, differences; 20 items) and
  `BoundsAlgebra.lean` (absolute value, reciprocal, product, quotient;
  7 items). No file for existence and uniqueness: both are collocated
  already. No file is created. The tables are in notes Q343.
- **Decided by the user (11 December 2026):**
  - The bounding theorems of Volume III, chapter 3, go into the project.
  - Where they go, as refined the same day ("The bounds of collections,
    families, classes, unions, inter, set diff, complements,
    finite/infinite amounts of i think belong in order theory. The
    arithmetic etc... belongs in analysis. I think. Opinions welcomed"):
    bounds under the set operations in `Aim/OrderTheory/`, the arithmetic
    in analysis. Held with "I think"; his first word that day was "not in
    order theory".
  - They are proved "old school": each law by its own argument from the
    definitions and the approximation lemma. No order isomorphism and no
    Galois connection ("Order iso is a good later. Were nowhere near
    Galois").
  - The order-isomorphism route comes later, and after it the theorems
    that join the two routes ("add equivalence theorems later").
- **Scope:** the missing items of Volume III, chapter 3, as listed in
  [lra-coverage-bounds-sets-order.md](architecture/lra-coverage-bounds-sets-order.md):
  bounds under union, subset, translation, dilation and reflection; the
  supremum and infimum of `A + c`, `c A`, `-A`, `A + B`, `A - B`, `A B`,
  `A⁻¹`; the ε form of the supremum; the absolute-value form of "bounded".
- **Added the same day** ("Need bounds/ extremely for intervals as well,
  balls to essentially anything that can thunk to a set", and "We should
  have an equivalence theorem for all the sets and reduce work"):
  - bounds and extrema of each kind of interval and ray, and of balls on
    the real line;
  - theorems that carry a bound from one set to another, so that each new
    kind of set costs one line and not a new proof. Candidates checked in
    scratch, not agreed: sets with the same upper bounds have the same
    least upper bound; a set between two sets with the same least upper
    bound has it too; on the line a ball is an interval; "bounded" in its
    five forms (bounded above and below, inside an interval, inside a
    ball, `abs x ≤ M`, the metric `IsBounded`).
- **Intervals (12 December 2026):** the bounds and extrema of intervals
  and rays are worked as INT-001, with the set operations on intervals.
- **Breakout (11 December 2026)**, asked for by the user ("what is the
  final break out of where the new bounds theorems go"). Of the 104 items
  of Volume III ch. 3: 27 are in `Aim/OrderTheory/` already; 30 are new
  for order theory; 35 are new for analysis; 12 wait (8 on monotone
  functions and continuity, 4 on the rationals). Volume I adds no new
  bounds statement. The sorting follows his split; the file names in the
  list are a proposal. The list is in
  [Where the Volume III bounds items go](architecture/lra-coverage-bounds-sets-order.md#where-the-volume-iii-bounds-items-go).
- **Direction (11 December 2026), by the user:** "The volume 3 theorems
  in the project should probably be declared over an ordered field,
  except those requireng completnes". Read as: `[OrderedField F]` where
  the volume says `ℝ`, and completeness only where it is used. With the
  supremum as a hypothesis (`IsLUB A a`) none of the arithmetic items
  needs completeness; only the existence statements do. Sample statements
  typecheck in scratch over `[OrderedField F]` and
  `[CompleteOrderedField F]`.
- **Decision (11 December 2026), by the user ("Bare order"):** the
  order-only items are declared over the order they use (`[LE X]`,
  `[Preorder X]`, `[PartialOrder X]` or `[TotalOrder X]`), not over an
  ordered field. They stay in `Aim/OrderTheory/`, which imports no
  algebra.
- **Order of work (11 December 2026), by the user:** "We should start
  with the simple Log glb lemmas and work down to the arithemtic. But
  this is where the actuaal analysis starts. Chapter 1". Read as: the
  least upper bound and greatest lower bound lemmas first, the arithmetic
  last. The simple lemmas already stated and open: 18 of 22 in
  [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean) and both in
  [Completeness.lean](Aim/OrderTheory/Bounds/Completeness.lean).
  **Progress (11 December 2026):** `Bounds.lean` is complete, 22 of 22,
  in his commit `ced608d`; `lake build Aim.OrderTheory.Bounds.Bounds` reports no
  `sorry`. The two in `Completeness.lean` (lines 69 and 83) are open.
  **Progress (12 December 2026):** `exists_isGLB` and
  `exists_mem_gt_of_lt_isLUB` are proved by him, in his commit `c37c35c`;
  `lake build Aim.OrderTheory.Bounds.Completeness` succeeds and reports no
  `sorry` in the file. Every statement in `Bounds.lean` and
  `Completeness.lean` is now proved.
- **The dual order (11 December 2026), added at the user's request ("You
  add it"):** [OrderDual.lean](Aim/OrderTheory/OrderDual.lean) defines
  `OrderDual X`, its `≤`, and antisymmetry in the dual. With it a
  lower-side theorem is the upper-side theorem called with
  `(X := OrderDual X)`. The proofs in `Bounds.lean` are not changed, and
  the decision "old school" above stands. Metaprogramming for duality is
  ruled out by the user ("The meta programming is straight out").
  `lake build` succeeds (228 jobs); the conventions check passes.
- **Not decided:**
  - the folder and the file names ("maybe analysis/bounds or something");
  - which items "most" leaves out;
  - how the sets `A + B`, `c A`, `-A` are written: set-builder in each
    statement, or named definitions;
  - who writes the statements;
  - whether the fourteen problems of note Q172 belong here.
- **A test for the split (Claude's suggestion, not decided):** a
  statement that mentions only `≤` and set operations is order theory; one
  that mentions `+`, `*`, `-x` or `|x|` is analysis. It is the import
  rule read backwards.
- **Constraint:** `Aim/OrderTheory/` imports no algebra, so a statement
  that uses `+` and `≤` together sits where both can be imported.
- **Waits on other items:** "a finite union of bounded sets is bounded"
  needs finite sets (CARD-001). The two-set form and the form for a family
  with one common bound do not.
  `Aim/Analysis/` has subfolders with aggregators already (`Calculus`,
  `Discrete`, `Euclidean`).
- **Completion condition:** the agreed statements are in the project and
  proved, `lake build` succeeds, and `python scripts/check_conventions.py`
  passes.
- **Not in scope:** order isomorphisms and Galois connections (later, by
  his word); the eight image theorems that need continuity; the eight
  examples that need the rational numbers or a square root of 2.
- **Context:** the working notes,
  [Q171 to Q190](Aim/Topology/Topology/NOTES.md).
- **Reading and lecture notes (11 December 2026):** the reading list is in
  Q190. The lecture notes for the API already in `Bounds.lean` and
  `Completeness.lean` are the Google Doc "BoundsAndExtrema" in the Drive
  folder AdvancedMath; its generator is
  `output/docs/bounds-and-extrema/build.py` (git-ignored). Extend the
  notes as statements are added.

## BND-002 — `IsMaximal` and `IsMinimal` on an order that is not antisymmetric

- **Status:** planned (the user, 12 December 2026: "Add all three", after
  a pasted review of the repository). No decision on the fix.
- **The point:** [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean), lines 185 and
  193, defines `IsMaximal S a` as `a ∈ S ∧ ∀ x, x ∈ S → a ≤ x → a = x`,
  with only `[LE X]`. This is the definition of Davey and Priestley, 1.23,
  who work in partial orders. Where two different elements are each below
  the other, an element can be greatest and not maximal. Checked in
  scratch on 12 December 2026: with every element below every other on a
  type with two elements, `left` is the greatest element of the whole
  type and neither element is maximal.
- **What already holds:** `IsGreatest.isMaximal` and `IsLeast.isMinimal`
  in the same file ask for `[IsLEAntisymm X]`, the law that fails in that
  example. No false statement is proved.
- **Completion condition:** a decision recorded here among: keep the
  definition and say in its comment that it is the notion for partial
  orders; ask for antisymmetry in the definition; or use the form that
  ends in `x ≤ a`, which Mathlib's `Maximal` uses and which agrees with
  the present one on a partial order. The files brought in line with the
  decision, `lake build` and the conventions check passing.
- **Depends on it:** the theorems on maximal and minimal elements in
  [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean), and the chain and antichain
  statements in [Chains.lean](Aim/OrderTheory/Chains.lean), lines 239 to
  262 and after. They are stated with the present definition.
- **Not decided:** which of the three, and who writes it.
- **Context:** working notes, [Q246](Aim/Topology/Topology/NOTES.md).

## INT-001 — Intervals that work: membership, bounds, extrema, set operations

- **Status:** active: the user began step 1 by 13 December 2026 (see
  "Where it stands"). Planned on 12 December 2026 (the user: "Intervals need to
  work", and, of the first four steps below, "add the general equivalence
  and the six preorder rows now, prove the upper side directly, and add
  the dual bridging lemmas at the same time since every later lower-side
  theorem will use them"; asked for as "a backlog item for tomorrow").
  Nothing of steps 2 to 6 is written. No statement of those steps was
  compiled: the session that listed them had no Lean toolchain.
- **Relation to BND-001:** this item carries the line "bounds and extrema
  of each kind of interval and ray" of BND-001, and adds the set
  operations on intervals, which BND-001 does not list. Balls on the real
  line, the carry lemmas other than the one in step 2, and the arithmetic
  stay in BND-001. The decisions of BND-001 apply here: "old school"
  proofs, "Bare order", no metaprogramming for duality.
- **Where it stands (13 December 2026, the working tree, not committed):**
  counted with `python scripts/proof_status.py --folder OrderTheory --files`;
  `lake build Aim.OrderTheory.OrderTheoryAggregator` succeeds. The text scan
  of `origin/main` at `c37c35c` on 12 December 2026 had 2 proved and 11 open
  in `Intervals.lean`, and 0 proved and 3 open in `Between.lean`.
  - [Intervals.lean](Aim/OrderTheory/Intervals.lean): 9 proved (the eight
    membership lemmas `mem_Icc_iff`, `mem_Ico_iff`, `mem_Ioc_iff`,
    `mem_Ioo_iff`, `mem_Ici_iff`, `mem_Ioi_iff`, `mem_Iic_iff`,
    `mem_Iio_iff`, and `nonempty_Icc_iff`), 4 open (`Icc_subset_Icc_iff`,
    begun, with both directions ending in `sorry`; `setBelow_Icc_iff`;
    `setStrictlyBelow_Icc_iff`; `egliMilner_Icc_iff`).
    **Added 14 December 2026, at the user's request:** `left_mem_Icc`
    (`a ≤ b → a ∈ Icc a b`) and `right_mem_Icc` (`a ≤ b → b ∈ Icc a b`),
    over `[LE X] [IsLERefl X]`, both open. The file is then 9 proved and
    6 open of 15. On that day `Icc_subset_Icc_iff` has an unsolved goal
    (its right-to-left bullet is not written), so the file does not build.
  - **`DenselyOrdered` moved (14 December 2026), by the user's "Yes":**
    from `Bounds/Completeness.lean` to
    [Between.lean](Aim/OrderTheory/Between.lean), so that an interval
    lemma can assume density without importing completeness. The name and
    namespace are unchanged. Mathlib has the class in its base order file
    (`Mathlib/Order/Basic.lean`). Evidence:
    `lake build Aim.OrderTheory.Between Aim.OrderTheory.Bounds.Completeness`
    and `lake build Aim.Algebra.AlgebraAggregator` succeed; the conventions
    check passes. Not verified: the files that import `Intervals.lean`
    (metric spaces, topology), because `Intervals.lean` does not build.
    **Added the same day, at the user's request:** `nonempty_Ioo_iff`
    (`Nonempty (Ioo a b) ↔ a < b`, over `[Preorder X] [DenselyOrdered X]`)
    in `Intervals.lean`, open, with `import Aim.OrderTheory.Between`. The
    user proved `left_mem_Icc` and `right_mem_Icc`; the file is then
    11 proved and 5 open of 16.
  - [Between.lean](Aim/OrderTheory/Between.lean): 3 proved
    (`StrictlyBetween.between`, `Between.le`, `StrictlyBetween.lt`), 0 open.
  - The whole folder: 115 proved and 103 open of 218.
  - Nothing in the project gives the set of bounds of any particular set.
    There is no theorem joining an interval to `upperBounds`,
    `lowerBounds`, `IsGreatest`, `IsLeast`, `IsLUB` or `IsGLB`, none
    joining `Set.Icc` to `Between`, and none on the union, intersection,
    complement or difference of intervals.
  - [OrderDual.lean](Aim/OrderTheory/OrderDual.lean) has the type, its
    `≤` and antisymmetry. It has no `<`, no reflexivity and no
    transitivity in the dual.
- **Scope, part 1, in the order of work.** Steps 2 to 4 are the user's
  recommendation quoted above. Order levels follow "Bare order".
  1. *The statements already in the files.* Prove the six open membership
     lemmas (each is the definition unfolded, as `mem_Icc_iff` is), then
     the five open `Icc` statements and the three `Between` lemmas. Every
     later step rewrites with the membership lemmas.
  2. *The general equivalence*, over `[Preorder X]`:
     `IsLUB S b ↔ upperBounds S = Set.Ici b`, and its dual
     `IsGLB S a ↔ lowerBounds S = Set.Iic a`. Left to right uses
     transitivity, right to left reflexivity. It gives the carry lemma of
     BND-001 (sets with the same upper bounds have the same least upper
     bound) in one line.
  3. *The six preorder rows:*
     - `a ≤ b → upperBounds (Set.Icc a b) = Set.Ici b`
     - `a ≤ b → lowerBounds (Set.Icc a b) = Set.Iic a`
     - `a < b → upperBounds (Set.Ioc a b) = Set.Ici b`
     - `a < b → lowerBounds (Set.Ico a b) = Set.Iic a`
     - `upperBounds (Set.Iic b) = Set.Ici b`
     - `lowerBounds (Set.Ici a) = Set.Iic a`

     The upper-side rows are proved directly. The hypothesis puts the
     closed endpoint in the set; without it the interval is empty and
     every element is a bound.
  4. *The dual bridge*, in `OrderDual.lean`: reflexivity and transitivity
     instances for `OrderDual X` (the file's own rule: "a law not yet
     listed is added when a proof first needs it"), and three lemmas: the
     lower bounds of `S` in `X` are its upper bounds in the dual;
     `Set.Iic b` in `X` is `Set.Ici b` in the dual; `Set.Icc a b` in `X`
     is `Set.Icc b a` in the dual. The lower-side rows of steps 2 and 3
     are then the upper-side rows called with `(X := OrderDual X)`. The
     half-open rows need `<` in the dual as well (an `LT` instance, and
     `Set.Ico a b` in `X` is `Set.Ioc b a` in the dual).
  5. *Closed ends are extrema*, over `[Preorder X]`:
     `a ≤ b → IsGreatest (Set.Icc a b) b`, `a ≤ b → IsLeast (Set.Icc a b) a`,
     `a < b → IsGreatest (Set.Ioc a b) b`, `a < b → IsLeast (Set.Ico a b) a`,
     `IsGreatest (Set.Iic b) b`, `IsLeast (Set.Ici a) a`. The least upper
     bound and greatest lower bound follow by `IsGreatest.isLUB` and
     `IsLeast.isGLB`, which are proved; `BddAbove`, `BddBelow` and
     `Bounded` for the bounded kinds follow from the endpoints being
     bounds (`b` is an upper bound and `a` a lower bound of each of
     `Icc`, `Ico`, `Ioc`, `Ioo`, with no hypothesis).
  6. *Set operations*, about fourteen statements:
     - rays cut out intervals, needing only `≤` and `<`:
       `Set.Ici a ∩ Set.Iic b = Set.Icc a b`,
       `Set.Ici a ∩ Set.Iio b = Set.Ico a b`,
       `Set.Ioi a ∩ Set.Iic b = Set.Ioc a b`,
       `Set.Ioi a ∩ Set.Iio b = Set.Ioo a b`;
     - complements of rays, over `[TotalOrder X]` (by `not_le` and
       `not_lt`, which are proved): `(Set.Ici a)ᶜ = Set.Iio a`,
       `(Set.Iio a)ᶜ = Set.Ici a`, `(Set.Iic b)ᶜ = Set.Ioi b`,
       `(Set.Ioi b)ᶜ = Set.Iic b`;
     - complements of intervals, over `[TotalOrder X]`, from the two
       groups above and De Morgan (`compl_inter` is in the project):
       `(Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b`,
       `(Set.Ioo a b)ᶜ = Set.Iic a ∪ Set.Ici b`,
       `(Set.Ico a b)ᶜ = Set.Iio a ∪ Set.Ici b`,
       `(Set.Ioc a b)ᶜ = Set.Iic a ∪ Set.Ioi b`;
     - intersections, over a total order with `max` and `min`:
       `Set.Ioo a b ∩ Set.Ioo c d = Set.Ioo (max a c) (min b d)` and the
       same for `Set.Icc`. The line topology in
       [TopologicalSpace.lean](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean)
       is stated with `Set.Ioo` and wants the first of these.
- **Scope, part 2, after part 1:**
  - open ends, over a dense total order: `a < b → IsLUB (Set.Ioo a b) b`,
    `a < b → IsGLB (Set.Ioo a b) a`, the same at the open end of `Ico` and
    `Ioc` and for the rays `Iio`, `Ioi`, and "no greatest element" and "no
    least element" at an open end. These are false in a general partial
    order: in the integers `Set.Ioo 0 2` is `{1}`, with least upper
    bound 1;
  - rays are unbounded: `Set.Ici a` and `Set.Ioi a` are not bounded above
    where the order has no greatest element, and dually;
  - gluing (`a ≤ b → b ≤ c → Set.Ico a b ∪ Set.Ico b c = Set.Ico a c`,
    total order), removing an endpoint (`Set.Icc a b \ {b} = Set.Ico a b`,
    partial order), differences of rays, and the degenerate cases
    `Set.Ioo a a = ∅`, `Set.Icc a a = {a}`.
- **What the steps need that is open or missing:**
  - the intersection statements of step 6 need `max_lt_iff`, `lt_min_iff`,
    `max_le_iff` and `le_min_iff`; all twelve lemmas of
    [MinMaxComparisons.lean](Aim/OrderTheory/MinMaxComparisons.lean) are
    open;
  - [Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean) has six open
    (`ne_of_gt`, `le_of_eq`, `le_of_lt_or_eq`, `lt_of_le_not_ge`,
    `lt_of_lt_of_eq`, `lt_of_eq_of_lt`) and
    [TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean) five (`lt_or_ge`,
    `le_or_gt`, `lt_iff_not_ge`, `lt_or_gt_of_ne`, `ne_iff_lt_or_gt`).
    Steps 1 to 5 use `le_refl`, `le_trans`, `le_of_lt`, `lt_irrefl`,
    `lt_of_lt_of_le`, `lt_of_le_of_lt`, which are proved; gluing uses
    `lt_or_ge`;
  - part 2 needs a `DenselyOrdered` instance for an ordered field (from
    `midpoint_between` in
    [Halves.lean](Aim/Algebra/Arithmetic/Division/Halves.lean)) and a
    class saying "no greatest element" with an instance (from
    `lt_add_one`). Neither exists. Both sit in the algebra folder.
- **Constraints:**
  - `Intervals.lean` imports `SetOrder.lean`, which imports `Bounds.lean`.
    A statement that names both `upperBounds` and `Set.Ici` cannot go in
    `Bounds.lean`; it goes in `Intervals.lean` or a file that imports it;
  - `Aim/OrderTheory/` imports no algebra (as in BND-001);
  - `OrderDual.lean` says: "Write `OrderDual X` only inside
    `(X := OrderDual X)` in a proof. Do not give a variable in a statement
    the type `OrderDual X`." The three bridging lemmas of step 4 name the
    dual in their statements through `(X := OrderDual X)`. Whether that is
    inside the rule is to be settled when they are written.
- **Not decided:**
  - who writes the statements (open in BND-001 as well). The proofs are
    the learner's;
  - the files: everything in `Intervals.lean`, or new files beside it
    (bounds of intervals; set operations on intervals);
  - whether `Between` and `StrictlyBetween` are joined to `Set.Icc` and
    `Set.Ioo` by a lemma each (`x ∈ Set.Icc a b ↔ Between a x b`);
  - the name of the "no greatest element" class.
- **Completion condition:** the part 1 statements are in the project and
  proved, the fourteen statements already open in `Intervals.lean` and
  `Between.lean` are proved (four remain on 13 December 2026, all in
  `Intervals.lean`), `lake build` succeeds, and
  `python scripts/check_conventions.py` passes. Part 2 is closed
  separately, or moved to its own item.
- **Not in scope:** balls and the arithmetic of bounds (BND-001); finite
  unions of intervals (CARD-001); order isomorphisms; flashcards for the
  new statements (FLASH-001).
- **Context:** the plan in
  [lra-coverage-bounds-sets-order.md](architecture/lra-coverage-bounds-sets-order.md)
  lists "Bounds and extrema of the eight kinds of interval" under order
  theory.

## FCA-001 — Formal concept analysis: parked, to come back section by section

- **Status:** deferred (parked 16 December 2026).
- **What happened:** on 16 December 2026 another session added, in commit
  `0cf16ce`, four files after Ganter and Wille, *Formal Concept Analysis*,
  chapter 0 and chapter 1 through §1.2: five new types, 71 theorems of
  which 68 were holes, and 27 further `sorry`s inside definitions and
  instances. The user (16 December 2026): "I wanted to start studying the
  formal concept analysis, I didn't want to drop a whole new family of
  types. Does the code match our standards". The review (note Q464) found
  that it builds and passes the conventions check and does not meet the
  rules the check does not test. To "Park all four files (out of the
  build ...) and bring definitions back one section at a time as he
  reads, written to the rules" he said: "Park them".
- **Where it is:** [Parked/](Parked/README.md), folder
  `Parked/FormalConceptAnalysis/`: `CompleteLattice.lean`,
  `GaloisConnection.lean`, `FormalConceptAnalysis.lean`,
  `ContextReduction.lean`, `SourceCoverage.md`. Contents unchanged apart
  from `import` lines. The two aggregators were deleted. `lakefile.lean`
  has a second library, `Parked`, that is not a default target.
- **Scope of the item:** as he reads a section of the book, its
  definitions and statements come back under `Aim/`, written to the
  rules: own type binders; docstring with the English statement and the
  formal line; one statement per lemma; no `sorry` inside a definition or
  an instance; names looked up in the pinned Mathlib, no Greek letters or
  abbreviations; tactic-mode proofs; a test. He writes the proofs.
- **Decisions that are his and are open:** whether a context holds the
  sets `G` and `M` inside two types (the book, and the parked code) or is
  two types and a relation (Mathlib's `Concept α β r`); whether a complete
  lattice holds `sSup` and `sInf` as data (LAT-001); where the closure
  operator on an ordered set goes beside
  [ClosureSystem.lean](Aim/OrderTheory/ClosureSystem.lean).
- **Watching list** (videos he has named; started 17 December 2026):
  1. "[Коллоквиум]: Formal Concept Analysis: A Useful Example of Modern
     Mathematics", channel ФКН НИУ ВШЭ (HSE Faculty of Computer Science):
     <https://www.youtube.com/watch?v=Xuxm929tIRY&t=908s>. The link he
     gave starts at 15:08. Added 17 December 2026; not yet watched.
- **Completion condition:** to be set when the first section comes back.
- **Revisit trigger:** he starts reading Ganter and Wille, or names a
  section to bring back.
- **Evidence of the parking (16 December 2026):** `lake build` succeeds
  (277 jobs) with nothing under `Aim/` importing the parked files;
  `lake build Parked` succeeds (31 jobs); the 22 test files, the flashcard
  examples and the root sketches compile with no error;
  `python scripts/check_conventions.py` passes (306 files).
  `python scripts/proof_status.py`: 828 proved, 551 holes, 1379, 60.0%
  (before: 831, 622, 1453, 57.2%). `site/proof-map/data.json` regenerated.
  Notes Q464, Q465.

## LAT-001 — Lattices in order theory

- **Status:** active (1 January 2027, the user: "Lets create Lattices add
  a folder and add the boilerplate [...] then I can start adding as i get
  to things"). The folder
  [Aim/OrderTheory/Lattices/](Aim/OrderTheory/Lattices/LatticesAggregator.lean)
  exists with its aggregator and two placeholder files,
  [Interface/Lattice.lean](Aim/OrderTheory/Lattices/Interface/Lattice.lean)
  and [Theorems/Lattice.lean](Aim/OrderTheory/Lattices/Theorems/Lattice.lean).
  They have no declarations; the user writes them. The aggregator is
  imported by `OrderTheoryAggregator.lean`;
  `lake build Aim.OrderTheory.OrderTheoryAggregator` succeeds and
  `python scripts/check_conventions.py` passes (467 files). Note Q687.
  Until that day the status was deferred. (From 16 December 2026, commit `0cf16ce`, this
  line read "partially implemented for formal concept analysis": another
  session had added `Aim/OrderTheory/Lattices/CompleteLattice.lean`. The
  file was parked the same day at the user's word, FCA-001, and is now
  [Parked/FormalConceptAnalysis/CompleteLattice.lean](Parked/FormalConceptAnalysis/CompleteLattice.lean).
  Nothing under `Aim/` defines a lattice.)
- **Scope:** lattices as a subfolder of order theory,
  `Aim/OrderTheory/Lattices/`, with its aggregator
  `LatticesAggregator.lean`: lattice, complete lattice, distributive
  lattice and Boolean algebra, and fixed points of a monotone function. A
  lattice is defined as a partial order in which every pair has a least
  upper bound and a greatest lower bound; the form with two operations and
  the absorption laws is a theorem, not a second definition, so nothing is
  added to `Aim/Algebra`.
- **Completion condition:** to be set with the design.
- **Revisit trigger:** measure theory starts, or a second proof needs a
  fixed point of a monotone function, whichever comes first. (The trigger
  is Claude's suggestion, recorded on the user's "Yes, record it".)
- **Not a prerequisite for CARD-001 or ORD-001.** Countable sets use no
  lattice. Well-ordered sets need a total order. The fixed-point lemma
  that one proof of Schröder–Bernstein uses is the least fixed point of a
  monotone operator on sets, proved in
  [GeneratedSet.lean](Aim/Induction/GeneratedSet.lean) (IND-001, layer 1);
  that it serves that proof is not checked in Lean.
- **Expected consumers:** measure theory (a σ-algebra is a Boolean algebra
  of sets closed under countable unions, and the σ-algebra generated by a
  collection is a meet of σ-algebras); integration later (functions
  ordered pointwise); topology (the open sets under inclusion); and
  `IsOrderComplete` in
  [Completeness.lean](Aim/OrderTheory/Bounds/Completeness.lean), which is the
  conditionally complete case. Each can be done on sets or on the order
  directly first; the lattice is the general statement written once there
  are instances to join.
- **Context:** [order theory readings](Aim/OrderTheory/READINGS.MD)
  (Davey and Priestley, then Grätzer; no lattice chapter is page-checked).

## IND-001 — Generated sets, well-defined functions, and recursion proved once

- **Status:** active (started 1 December 2026 with generated sets). Each
  later step needs explicit authorization and starts only when the step
  before it is proved.
- **Scope:** three layers, so that induction and definition by recursion
  are proved once and reused.
  1. The set generated by a monotone operator on sets, with induction, the
     fact that it is closed, and inversion.
  2. Well defined: a single-valued relation, a total relation, and the
     theorem that a total single-valued relation is the graph of exactly
     one function. This is stage 2 of SET-001.
  3. The iteration theorem on a Peano system (Feferman 3.4) as an instance
     of layers 1 and 2, and from it the recursion whose step sees the
     index and recursion with a parameter, with no new graph argument.
- **Completion condition:** layers 1 to 3 are present, compile, and are
  proved, and `recursion` in
  [Recursion.lean](Aim/PeanoSystem/Theorems/Recursion.lean) is proved from
  them.
- **Progress (2 December 2026):** layer 1 is written and proved in
  [GeneratedSet.lean](Aim/Induction/GeneratedSet.lean): two definitions
  (`IsMonotoneOperator`, `generatedSet`) and five theorems, compiled cleanly
  with `lake build Aim.Induction.GeneratedSet`. Checks are in
  [tests/Induction.lean](tests/Induction.lean). `#print axioms` on the five
  theorems reports `propext` only, so none depends on an open statement.
  Layer 2 is written and not proved: `Relation.SingleValued` and
  `Relation.Total` in
  [FunctionGraph.lean](Aim/Relations/Graph/Interface/FunctionGraph.lean), `graph`
  in [Function.lean](Aim/Relations/Functions/Interface/Function.lean), and six learner
  stubs in [Graph.lean](Aim/Relations/Functions/Theorems/Graph.lean) (`mem_graph_iff`,
  `graph_singleValued`, `graph_total`, `graph_injective`,
  `Relation.exists_graph_eq`, `Relation.total_and_singleValued_iff`). Each
  was proved in a scratch file, so each is provable as stated; existence
  uses unique choice (`Classical.choose`). Examples are in
  [tests/Functions.lean](tests/Functions.lean). `Total` is totality on the
  whole type; the design's `TotalOn A` waits for a statement that needs a
  set. Layer 3 is not written.
- **Design change (3 December 2026):** layer 3 is redesigned around a
  triple of carrier set, step and start, agreed with the user; see
  [the triple](architecture/natural-numbers.md#the-triple-carrier-set-step-and-start).
  Between layers 1 and 3 it adds `generatedFrom a R`, the set generated from
  a start along a step relation, with one induction theorem whose instances
  are forward and backward induction. The Peano system is
  `IsPeanoSystem S f a`; the iteration theorem and the isomorphism of Peano
  systems are stated for triples, and `recursion` is the case of the whole
  type. The definitions and statements were typechecked in a scratch file,
  and all but existence of the iteration and the isomorphism were proved
  there. No Lean file was added. The generated layer and the triple depend
  only on proved theorems; the iteration theorem still waits for layer 2,
  and on a carrier set also for `Relation.TotalOn` (NAT-001 decision 6,
  open). The scope and completion condition above are unchanged.
- **Progress (16 December 2026):** the generated layer between layers 1
  and 3 is written on the user's instruction: `stepFrom` and
  `generatedFrom` with five learner stubs in
  [GeneratedFrom.lean](Aim/Induction/GeneratedFrom.lean), and
  `IsPeanoSystem S f a` with four learner stubs under
  `Aim/PeanoSystem/` (see NAT-001). Each stub was proved in a scratch file
  from proved theorems only. `python scripts/proof_status.py` gives
  Induction 5 of 10. The iteration theorem (layer 3) is not written.
- **Deferred:** recursion on any freely generated set (Enderton, *A
  Mathematical Introduction to Logic*, §1.4, p. 39). Revisit trigger: a
  second consumer, such as the formulas of a language in LOGIC-001. A second
  source, added to the library on 3 December 2026 and page-checked:
  Newstead, *An Infinite Descent into Pure Mathematics*, §12.2,
  Theorem 12.2.21, p. 455 (structural recursion) and Theorem 12.2.28, p. 457
  (structural induction); see the
  [number systems readings](Aim/NumberSystems/READINGS.MD). The trigger is
  unchanged.
- **Dependencies:** layer 1 needs only proved set theorems. Layer 2 needs
  the type of relations (SET-001). Layer 3 is stage 2 of NAT-001.
- **Consumers:** NAT-001 stages 2, 3 and 6; later the transitive closure of
  a relation and generated substructures in algebra. Since the direction to
  follow Landau (NAT-001, third design change), the arithmetic and order of
  the natural numbers no longer wait for this item: Landau proves the
  existence of `+` and `·` directly. This item is the work beside the book
  that the isomorphism of Peano systems and later definitions by recursion
  need.

## NAT-001 — Peano systems, iteration, and arithmetic on the natural numbers

- **Status:** planned (plan written 30 November 2026 and revised 3 December
  2026; of its ten decisions, 1, 2, 3, 4, 5, 7, 8, 9 and 10 are settled
  and 6 is open; stage 4 and step L0 were written on 3 December 2026 on
  the user's instruction, and each later step needs the one before it
  proved; step L0 was proved by the user on 4 December 2026).
  **Direction since 4 December 2026: formalize Landau, *Foundations of
  Analysis*, Chapter I, exactly, at his base 1, on a one-based system of
  its own, the counting numbers; the zero-based natural numbers are kept
  beside it.**
- **Addition characterization (27 December 2026):** [existence and uniqueness](Aim/NumberSystems/NaturalNumbers/Theorems/AdditionCharacterization.lean)
  are stated on a Peano system and remain learner exercises. The
  [LeanNat addition certificate](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumberAddition.lean)
  supplies the operation and its equations before the full contract.
- **Scope:** eleven stages, numbered 0 to 9 with 1b. The Peano system shown
  to be sound (it exists, its axioms are independent). Induction and the
  successor. Order and well order from the successor, with strong induction
  (stage 1b). The iteration theorem with the data and the function named by
  one predicate. The isomorphism of Peano systems and recursion whose step
  sees the index. The operation laws and bundles that arithmetic needs. The
  zero-based and one-based markers. Additive arithmetic and its bridge to
  the order. Landau's own system as a certificate. Multiplication.
  Exponentiation (stage 9)
  is deferred again. *Taken up on 10 December 2026 on the user's
  instruction; see the last paragraph of the design changes below.* The
  order of work is the Landau track of the third design change below, not
  the stage numbers.
- **Completion condition:** the ten decisions are settled with the user,
  and stages 0 to 8, with 1b, are present, documented, and compile, each
  stage started
  only when the statements it depends on are proved. Other learner proofs
  may remain explicit stubs; statement coverage must not be reported as
  proof completion.
- **Design:** [natural numbers](architecture/natural-numbers.md#plan). Its
  core definitions and the statements it marks as checked were typechecked
  in a scratch file; no Lean file was added.
- **Dependencies:** stages 0 to 3 need nothing that is missing. Stage 4 is
  track A of SET-001. Decision 3 was settled on 3 December 2026: the
  relation is a generated set of pairs, so the proof of the iteration
  theorem waits for layer 2 of IND-001. Stage 0 now also needs
  `Graph.inverse`, and stage 2 on a carrier set needs
  `Relation.TotalOn` (decision 6, open); both were written on 3 December
  2026 (see SET-001).
- **Progress (3 December 2026): stage 4 written, the first Lean of this
  plan.** Seven one-sided law classes were added to
  [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean): `IsAddZero`,
  `IsMulOne`, `IsZeroMul`, `IsMulZero`, `IsAddMul`, `IsAddLeftCancel`,
  `IsAddRightCancel`. The bundles the natural numbers will certify against
  are in [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean) and
  [Structures/Semiring.lean](Aim/Algebra/Structures/Semiring.lean). A field
  has each new law by an instance that cites the lemma already proved for
  it; no existing lemma was changed. Evidence: `lake build` passes, and
  [tests/Algebra.lean](tests/Algebra.lean) inhabits the bundles and derives
  `CommSemiring` and `AddCancelCommMonoid` for any field. This adds no
  proof hole. Not written: any certificate for the natural numbers, and
  every other stage. The general laws for an arbitrary operation (track A
  in full) are not written; the user asked to discuss them next.
- **Progress (3 December 2026, later): step L0 written on the user's
  instruction; its proofs are open.** The contract
  ([Interface/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean))
  carries `+` and `*` with the four equations `add_base`, `add_succ`,
  `mul_base` and `mul_succ` (decision 10), and writes the base `0` through
  a `Zero` instance (stage 5). The
  [LeanNat certificate](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean)
  supplies `Nat.add` and `Nat.mul`; its seven proof fields are learner
  stubs (three were there before, four are new).
  [Theorems/Axioms.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Axioms.lean)
  maps Landau's five axioms to the contract and states Axiom 5 for a set
  as one stub. All eight were proved in a scratch file. `lake build`
  passes. Also recorded in the plan: one contract with the algebra proved
  from it and no further split now; three readings of the contract (model
  theory, universal algebra, flat) as context only; and the discussion of
  general operation laws, where plain `op a b` is recommended and not
  settled. Next, when L0 is proved: L1, Landau's Theorems 1–3.
- **Progress (4 December 2026): the `LeanNat` certificate is proved by the
  user.** All seven proof fields of
  [Satisfies/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean)
  are closed, and the file builds with no `sorry`. `add_succ`, `mul_base`
  and `mul_succ` are closed by computation; proving them again by induction
  is NAT-002. One L0 proof is still open: Axiom 5 for a set,
  `mem_of_zero_mem_of_succ_mem` in
  [Theorems/Axioms.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Axioms.lean).
  L1 is not written.
- **Progress (16 December 2026): Feferman's Axiom 3.2 is a theorem, not
  an axiom.** Settled with the user the same day, after a Lean `axiom` was
  first added and then removed: the class `PeanoSystem N` is the statement
  to be satisfied, and each construction satisfies it by its certificate.
  Added
  [PeanoSystem/Theorems/Existence.lean](Aim/PeanoSystem/Theorems/Existence.lean)
  with `PeanoSystem.exists_of_instance` (any certificate gives existence),
  and `LeanNat.exists_peanoSystem` at the end of the
  [LeanNat certificate](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean).
  Both are proved, by Claude, as one-line corollaries; no proof hole was
  added. Evidence: `lake build`, `python scripts/check_conventions.py`,
  `tests/NaturalNumbers.lean` and `tests/Induction.lean` pass, and
  `#print axioms` reports no axioms for the first and only `propext` for
  the second. Also settled: the constructions stay side by side in the
  number-system `Constructions/` folders, the Peano folder gets no
  `Constructions/` of its own, and a set-based construction certifies in
  two stages (Peano system first, from the axiom of infinity of SET-002;
  then the arithmetic). Neither stage is written for Zermelo. See
  [numerals as sets](architecture/natural-numbers.md#numerals-as-sets-for-the-counting-numbers).
- **Progress (16 December 2026, later): the triple is written, and the
  Peano certificate is the triple.** On the user's instruction. Layer A:
  `stepFrom`, `generatedFrom` and five learner stubs in
  [GeneratedFrom.lean](Aim/Induction/GeneratedFrom.lean). Layer B:
  `IsPeanoSystem S f a` in
  [Interface/IsPeanoSystem.lean](Aim/PeanoSystem/Interface/IsPeanoSystem.lean),
  and four learner stubs in
  [Theorems/IsPeanoSystem.lean](Aim/PeanoSystem/Theorems/IsPeanoSystem.lean):
  `IsPeanoSystem.start_mem`, `step_mem`, `induction`, and
  `PeanoSystem.isPeanoSystem` (the class is one triple). On top of that
  stub, proved by Claude as one-line corollaries:
  `PeanoSystem.exists_isPeanoSystem`, `LeanNat.isPeanoSystem` and
  `LeanNat.exists_isPeanoSystem`. The class forms of existence are
  unchanged and still rest on no open proof. All nine stubs were proved in
  a scratch file against the definitions as written. Evidence:
  `lake build`, `python scripts/check_conventions.py` and
  `tests/Induction.lean` pass; `python scripts/proof_status.py` gives
  Induction 5 of 10 and PeanoSystem 5 of 10; `#print axioms` shows
  `sorryAx` under `LeanNat.isPeanoSystem` and
  `LeanNat.exists_isPeanoSystem`, and not under
  `LeanNat.exists_peanoSystem`. Not written: forward and backward
  induction as named instances, the iteration theorem on a triple, the
  isomorphism, the three non-examples, and the step from a triple on a
  carrier set to the class (decision 6). See
  [the triple](architecture/natural-numbers.md#the-triple-carrier-set-step-and-start).
- **Progress (16 December 2026, last): stage 1 stated, which is also
  Landau's Theorems 1–3 (step L1).** On the user's instruction, after a
  comparison with `lra-volume-ii` and `lra-lean`, both of which have this
  group. [Theorems/Successor.lean](Aim/PeanoSystem/Theorems/Successor.lean)
  has eight learner stubs on `PeanoSystem`: `succ_ne_base`, `succ_ne_succ`
  (Theorem 1), `succ_ne_self` (Theorem 2), `eq_base_or_exists_succ`
  (Feferman 3.3), `exists_succ_eq_of_ne_base`,
  `existsUnique_succ_eq_of_ne_base` (Theorem 3),
  `ne_base_iff_existsUnique_succ_eq` and `eq_base_iff_forall_succ_ne`. No
  predecessor is defined; each statement writes `succ m = n`. Each stub was
  proved in a scratch file as stated, with no axioms. Evidence:
  `lake build` and `python scripts/check_conventions.py` pass;
  `python scripts/proof_status.py` gives PeanoSystem 5 of 18. The
  comparison is recorded in
  [compared with Learning Real Analysis](architecture/natural-numbers.md#compared-with-learning-real-analysis);
  two deltas it lists are left open and are not commitments.
- **Design change (3 December 2026):** the Peano system is a triple of
  carrier set, step and start, `IsPeanoSystem S f a`, with the class
  `PeanoSystem N` as the triple on the whole type. Induction is stated once
  for any start and step relation, forward and backward. See
  [the triple](architecture/natural-numbers.md#the-triple-carrier-set-step-and-start)
  and IND-001.
- **Design change (3 December 2026, second):** four points agreed with the
  user, all in the design file and none written in Lean.
  1. The order of work is order and well order first, then `+`, `*`, `^`.
     The order is defined from the successor (new stage 1b); the eleven
     statements up to a total order were proved in a scratch file with no
     addition. Strong induction and the least-element principle are stated
     there and not proved. Exponentiation enters the scope as stage 9.
  2. Lean's `Nat`, as `LeanNat`, is the default model: the one fixed type
     other subjects use, known outside its construction only through the
     contract, as `Aim.Set` is.
  3. Three kinds of certificate: a construction satisfies the contract; the
     contract satisfies the algebra and the order, proved once; any two
     models are isomorphic. The contract carries `≤`, `+` and `*`, and a
     construction supplies them.
  4. The algebra is adjectives (one law, one side, one class) and nouns
     (bundles). The natural numbers earn their nouns by certificate.
  See [contract, default model and certificates](architecture/natural-numbers.md#contract-default-model-and-certificates),
  [order before addition](architecture/natural-numbers.md#order-before-addition)
  and [algebraic underpinnings](architecture/natural-numbers.md#algebraic-underpinnings-stage-4).
  The set-based constructions come later through adapters (SET-002).
- **Design change (3 December 2026, third): follow Landau.** The user asked
  that the work formalize Landau's Chapter I as closely as possible: his
  order (axioms, addition, ordering, multiplication), his numbering, his
  base `1` (superseded by the fourth change), and his proofs by induction
  on a set. Chapter I, pp. 1–18, was
  read against the page; the table is in
  [following Landau](architecture/natural-numbers.md#following-landau).
  This supersedes point 1 of the second change: the order is defined from
  `+` after addition, and exponentiation is deferred again (it is not in
  the chapter). The order of work is the Landau track, steps L0 to L4. It
  needs neither [Graph.lean](Aim/Relations/Functions/Theorems/Graph.lean), the
  triple nor the iteration theorem: Landau proves that `+` and `·` exist
  directly (Theorems 4 and 28). Both parts of Theorem 4 were proved in a
  scratch file on an abstract `PeanoSystem`. Decision 10 was settled
  later the same day: the contract carries `+` and `·`, the construction
  supplies them, and Theorems 4 and 28 are kept as existence and uniqueness
  theorems, not as the definitions. Nothing is open ahead of step L0.
- **Design change (3 December 2026, fourth): base 0.** The user chose to
  formalize the chapter for the zero-based system, so Lean's `Nat` is the
  model directly. This supersedes "his base `1`" in the third change.
  Landau's statements are kept under his numbers. Seven (7, 9, 18, 24, 32,
  33, 35) gain a nonzero hypothesis, each with a counterexample showing the
  hypothesis is needed; Definitions 2 and 3 need `u` nonzero; 29 theorems
  are unchanged in statement. A few identity and absorbing lemmas are
  added. Landau's own system is one later certificate on the nonzero
  elements (stage 7), not a second development. The analysis was done by
  hand and is not checked in Lean. See
  [base 0](architecture/natural-numbers.md#base-0-what-changes-in-landaus-chapter).
- **Design change (4 December 2026, fifth): Landau on his own one-based
  system.** The user decided to separate Landau's chapter from the
  zero-based natural numbers: it is formalized exactly, at base `1`, for a
  system the user calls the whole numbers, `W`, so that no statement needs
  adjusting and each proof maps back to the book. This supersedes the
  fourth change for the Landau track, and the part of the second and third
  changes that made Landau's system one certificate on the nonzero
  elements. The zero-based contract, the `LeanNat` certificate and
  `mem_of_zero_mem_of_succ_mem` are unchanged. The Landau track is now: L0,
  the one-based contract, a model with its certificate, and Axiom 5 for a
  set; L1 to L4 as before, in his statements. A contract, a model and
  Theorems 1 and 2 were typechecked in a scratch file; no Lean file was
  changed. Open, each with a recommendation in the design: the name (in
  common usage "whole numbers" start at `0`); the model; whether Axiom 5
  and Theorems 1–3 are stated once on `PeanoSystem`; decision 10 for `W`;
  and where the arithmetic and order of the zero-based system now come
  from, which the consumers below need. See
  [Landau on his own one-based system](architecture/natural-numbers.md#landau-on-his-own-one-based-system).
- **Progress (4 December 2026, later): Landau's axioms read on
  `PeanoSystem`.** Settled by the user: the axioms are stated on the Peano
  system, with the first number written `base`, so one statement serves
  the zero-based and the one-based system. Added
  [PeanoSystem/Theorems/Axioms.lean](Aim/PeanoSystem/Theorems/Axioms.lean)
  with Axiom 5 for a set, `PeanoSystem.mem_of_base_mem_of_succ_mem`, as a
  stub. The zero-based `mem_of_zero_mem_of_succ_mem` is kept as that
  theorem with `base` written `0`, also a stub. Both were proved in a
  scratch file; `lake build` passes. These two are the open proofs of L0.
  The user also said that both systems are kept for teaching, because many
  textbooks are one-based. The name of the one-based system was settled
  by the user the same day: **the counting numbers**; the natural numbers
  are the zero-based system. The contract for the counting numbers is not
  written, and its Lean names and its entry in
  [conventions.json](Aim/Common/conventions.json) are chosen when it is.
  Also settled by the user that day: the contract has the same shape as
  `NaturalNumbers` (a `PeanoSystem` with `+` and `*` and four equations,
  so decision 10 holds for it too), and the two systems differ in which
  law classes they have instances of; the counting numbers have no
  additive identity. The shape was typechecked in a scratch file. The
  model was settled last: a construction of its own that supports
  induction (an inductive type with the constructors `one` and `succ` was
  typechecked in scratch), not `LeanNat`, which is a construction of the
  natural numbers only. Still open: where the arithmetic and order of the
  zero-based system come from, and the Lean names.
- **Decided (4 December 2026, last): two bases, and numerals as sets.**
  By the user: a distinguished element is a base and nothing else, `0`
  for the natural numbers and `1` for the counting numbers, so the natural
  numbers get no `1`. The natural numbers are implemented by Lean's `Nat`
  (`LeanNat`, done). The counting numbers are constructed as sets, by
  Zermelo's or von Neumann's numerals, not by an inductive type; this
  supersedes the model recorded just above. The construction needs a type
  of sets whose elements are sets (SET-002, deferred), the triple, the
  step from a carrier set to the contract (decision 6), and `+` and `*`
  from Landau's Theorems 4 and 28. A Zermelo-style carrier with Axiom 5
  was typechecked in a scratch file from the proved generated-set
  theorems. Landau's theorems on the contract do not wait for it. See
  [numerals as sets](architecture/natural-numbers.md#numerals-as-sets-for-the-counting-numbers).
- **Order of work (set by the user on 4 December 2026).** It replaces the
  Landau track as the order, and answers what follows L0.
  1. Finish L0: Axiom 5 for a set, on `PeanoSystem` and with `0`.
     **Done on 4 December 2026:** the user proved both forms. Evidence:
     `lake build` passes, and the contract, the `LeanNat` certificate,
     [PeanoSystem/Theorems/Axioms.lean](Aim/PeanoSystem/Theorems/Axioms.lean)
     and
     [NaturalNumbers/Theorems/Axioms.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Axioms.lean)
     have no `sorry`.
  2. Addition on the natural numbers, at base `0`. Read here as Landau's
     §2 with the
     [base 0](architecture/natural-numbers.md#base-0-what-changes-in-landaus-chapter)
     section as the guide, and with what it needs of Theorems 1–3.
     **Stated on 4 December 2026, on the user's instruction ("addition
     layer only"); the proofs are open.**
     [Theorems/Addition.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean)
     has six learner stubs: `zero_add`, `succ_add`, `add_assoc`
     (Theorem 5), `add_comm` (Theorem 6), `add_left_cancel` (Theorem 8)
     and `add_right_cancel`. Five of them are each followed by the law
     instance that cites it; `succ_add` is there because `add_comm` needs
     it. All six were proved in a scratch file, so each is provable as
     stated. Not stated: Theorem 4, Theorem 7, Theorem 9 and
     `a + 1 = succ a`. Evidence: `lake build` and every file under
     `tests/` pass. **Proved on 5 December 2026:** the user proved
     `zero_add`, `succ_add` and `add_assoc`; `add_comm`,
     `add_left_cancel` and `add_right_cancel` were written by Claude on
     the user's instruction ("Complete the proofs in addition"). The file
     has no `sorry`. Evidence: `lake build` and every file under `tests/`
     pass, and `#print axioms` reports no axioms for any of the six.
  3. The order `≤` on the natural numbers (added by the user later the
     same day). **Stated on 4 December 2026, on the user's instruction;
     the proofs are open.** The contract in
     [Interface/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean)
     now carries `≤`, `<` and the decision of `a ≤ b`, with two
     statements: `a ≤ b ↔ ∃ d, b = a + d` and `a < b ↔ a ≤ b ∧ ¬b ≤ a`.
     The choice of these two is recorded as open to the user's review.
     The `LeanNat` certificate supplies `Nat.le`, `Nat.lt` and
     `Nat.decLe`, and its two new proof fields are learner stubs, so that
     certificate has open fields again.
     [Theorems/Ordering.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Ordering.lean)
     has five learner stubs: `le_refl`, `le_trans` (Theorem 17),
     `le_antisymm`, `le_total` (Theorem 10 for `≤`) and
     `add_le_add_right` (Theorem 19 for `≤`), each followed by its law
     instance. All seven were proved in a scratch file against the
     contract as it now stands. Not stated: the theorems about `<`,
     Theorem 10 as "exactly one of three", and Theorem 27. Evidence:
     `lake build`, every file under `tests/` and
     `python scripts/check_conventions.py` pass. **Proved by the user on
     5 December 2026:** all five; the file has no `sorry`. Evidence:
     `lake build`, every file under `tests/` and
     `python scripts/check_conventions.py` pass, and `#print axioms`
     reports only `propext` for each of the five. **Certificate closed
     by the user (verified 6 December 2026):** the two order fields of
     the `LeanNat` certificate, `le_iff_exists_add` and
     `lt_iff_le_not_le`, are proved from Lean's core lemmas about `Nat`,
     so
     [Satisfies/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean)
     has no `sorry` and `Aim/NumberSystems` has no proof hole. Evidence:
     `lake build`, every file under `tests/` and
     `python scripts/check_conventions.py` pass, and `#print axioms` on
     the instance reports only `propext`.
  4. After addition, light metric topology, then analysis, concrete
     linear algebra over `R^n`, and ODE together (ANA-001; revised by the
     user on 5 December 2026). Bring in the natural-number order facts
     needed for indexing and sequences as they arise.
  5. ALG-001 and RAT-001 remain separate deferred work, not prerequisites
     to starting ANA-001. Rational-specific results wait for RAT-001.

  The multiplication of the natural numbers, and the counting numbers
  with Landau's chapter in his own form, are not ahead of analysis. They
  are written when a later subject needs them or when the user returns to
  them.

  **No new statements until the proofs catch up** (the user, 4 December
  2026): nothing more is added to the Lean sources until the proof side
  has caught up, because the night that doubled the stubs in algebra and
  arithmetic left too large a backlog. Steps 2 to 6 are an order, not an
  authorization to write their statements. On that day
  `python scripts/proof_status.py` counted 268 of 532 declarations with a
  proof hole, 75 of them in `Aim/Algebra` and 90 in `Aim/OrderTheory`.
  The statements of steps 2 and 3 were each written on a separate
  instruction from the user the same day; the rule stands for everything
  else. After them the count is 278 of 561, with 12 of the 34 in
  `Aim/NumberSystems` open: six for addition, five for the order, and the
  `LeanNat` certificate. On 5 December 2026, with `zero_add` proved, it
  is 277 of 561, with 11 of the 34 open. On 6 December 2026, with
  addition, the order and the certificate proved, it is 266 of 561, with
  none of the 34 open; 75 remain in `Aim/Algebra` and 90 in
  `Aim/OrderTheory`.
- **Checked (4 December 2026): Lean's notation on the natural numbers.**
  Asked by the user before addition is built. As the repository stands,
  `m + 4 = n` does not elaborate, on any system or on `LeanNat`: there are
  no numerals above `0`. One `One` instance on the contract, `succ 0`,
  makes every literal work through
  [Numerals.lean](Aim/Algebra/Numerals.lean); this is the `1` the user
  decided against the same day, and it is his to reopen. An order carried
  by the contract as `+` is, with the construction supplying Lean's, is
  decidable and computes on `LeanNat`; an order defined from `+` does not.
  All of it was run in a scratch file. **Settled and written the same
  day:** the user chose `1` in the contract file beside `0`, as `succ 0`,
  once for every construction; this reverses "no `1`" in the entry below.
  [Interface/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean)
  has the `One` instance and `one_eq_succ_zero` and imports the numerals;
  [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean) checks that
  `m + 4 = n` elaborates. Evidence: `lake build` and the test file pass,
  and no proof hole was added. The contract carries the order: settled
  and written later the same day (step 3 above). See
  [writing with Lean's notation](architecture/natural-numbers.md#writing-with-leans-notation-numerals-and-the-order).
- **Raised (4 December 2026): named constants in a construction.** The
  user proposed that a construction name its distinguished element and
  operations as its own constants (for `LeanNat`: `zero`, `succ`, `add`,
  `mul`), which the certificate hands to the contract. On a scratch copy
  the user's seven certificate proofs pass unchanged. Not applied. The
  user's wish to build the number systems through model theory later, with
  a language of `+`, `·`, `0` and `1`, is recorded as context in the
  design; it belongs to LOGIC-001 and is not planned here.
- **Progress (6 December 2026): the natural numbers checked against
  Mathlib's `ℕ`.** Asked for by the user, who wants each number system to
  be testable against Mathlib's, and who said the proofs in the validation
  package are Claude's to write, not exercises.
  [validation/mathlib/AimMathlibValidation/NaturalNumbers.lean](validation/mathlib/AimMathlibValidation/NaturalNumbers.lean)
  now shows that the conversion between `Aim.LeanNat` and `ℕ` respects
  `0`, `1`, the successor, `+`, `*`, `≤` and `<`; states the eleven
  theorems of `Theorems/Addition.lean` and `Theorems/Ordering.lean` and
  the four defining equations of the contract again on `ℕ` (namespace
  `FromContract`), each proved from the project's theorem and the
  conversion lemmas only; and compares each with Lean's core theorem and
  with Mathlib's general theorem by an equation of proofs, which Lean
  accepts only when the statements are the same. Found: the project's
  `add_le_add_right` has the statement of Lean core's
  `Nat.add_le_add_right` and of Mathlib's `add_le_add_left`; Mathlib's
  `add_le_add_right` at this version adds on the left. Not changed.
  Also found: the validation package did not build, because
  [Aim/Common/Common.lean](Aim/Common/Common.lean) declared `expandLemma`
  at the root, the name Mathlib uses. The five macro functions are now
  `Aim.Common.expandLemma` and so on; the keywords and their syntax names
  are unchanged. Evidence: `lake build` in `validation/mathlib` and at the
  root, every file under `tests/` and
  `python scripts/check_conventions.py` pass. Not done: anything for the
  reals.
- **Progress (6 December 2026, later): `ℕ` and any system.** On the
  user's instruction ("get that last theorem in place for full
  interoperability"), written and proved by Claude in the validation
  package.
  [validation/mathlib/AimMathlibValidation/NaturalNumbersIsomorphism.lean](validation/mathlib/AimMathlibValidation/NaturalNumbersIsomorphism.lean)
  (superseded later the same day: the maps and their lemmas moved into
  `Aim/`, see the next entry) defined `fromNat N : ℕ → N` for any
  `[Aim.NaturalNumbers N]` by Lean's
  recursion on `ℕ`, and proves that it respects `0`, `1`, the successor,
  `+`, `*`, `≤` and `<`, that it is one-to-one and onto, and that it is
  the only map respecting `0` and the successor. `toNat N` is its inverse
  (chosen, so it does not compute) with the same lemmas, and
  `exists_isomorphism` collects them. The namespace `FromMathlib` carries
  five theorems of `ℕ` to any system: `add_comm`, which is compared with
  the project's own, and `mul_comm`, `mul_assoc`, `left_distrib` and
  `lt_succ_self`, which are not yet proved from the contract. Evidence:
  `lake build` in `validation/mathlib` and at the root, every file under
  `tests/` and `python scripts/check_conventions.py` pass; `#print axioms`
  shows no `sorryAx` (only `propext` and `Classical.choice`). This is not
  stage 3: the isomorphism of two arbitrary Peano systems, from the
  project's own `recursion`, is still unwritten in `Aim/`, and nothing in
  `Aim/` may cite the validation package.
- **Progress (6 December 2026, last): Lean's `Nat` used with a system of
  natural numbers, in `Aim/`.** Decided by the user: indices and
  dimensions (`Fin n`) are Lean's own `Nat`, and a Lean `Nat` must be
  usable in a computation with the project's numbers ("Do it, proved": the
  proofs are Claude's, moved from the validation package and restated).
  [Aim/Algebra/Numerals.lean](Aim/Algebra/Numerals.lean) has
  `leanNatCast`, which reads `n : Nat` in any type with `0`, `1` and `+`
  as `0` with `1` added `n` times, a low-priority `NatCast` instance so
  that Lean inserts it (shown `↑n`), and `leanNatCast_zero`,
  `leanNatCast_add_one`, `leanNatCast_one` and `numeral_eq_leanNatCast`.
  [Theorems/LeanNatCast.lean](Aim/NumberSystems/NaturalNumbers/Theorems/LeanNatCast.lean)
  is new: `add_one` (`a + 1 = succ a`, which NAT-001 had left unstated);
  that `↑` respects the successor, `+`, `*`, `≤` and `<`, is one-to-one
  and onto, and is the only map respecting `0` and the successor; and
  the inverse `toLeanNat` (chosen, so it does not compute) with the same
  theorems. So `a + n ≤ b` is accepted for `a b : N` and `n : Nat`.
  The validation file
  [NaturalNumbersIsomorphism.lean](validation/mathlib/AimMathlibValidation/NaturalNumbersIsomorphism.lean)
  no longer has its own `fromNat` and `toNat`; it uses these. Evidence:
  `lake build` at the root and in `validation/mathlib`, every file under
  `tests/`, the flashcard examples, `python scripts/check_conventions.py`
  and `python scripts/build_notation.py --check` pass; `#print axioms`
  shows no `sorryAx` for any of the new theorems;
  `python scripts/proof_status.py` counts 266 of 586 with a hole, the
  same 266 as before. Known limits: an element of `N` is not accepted
  where Lean asks for a `Nat` (write `toLeanNat a`); on `Aim.LeanNat`
  itself `a + n` is rejected, because a `Nat` is already a `LeanNat` and
  Lean inserts no map (write `Nat.cast n`); in a file that imports
  Mathlib a literal from `2` upward in a project type is read as `↑2`
  and not as `1 + 1` (equal, by `numeral_eq_leanNatCast`). Not done, and
  not started: the same theorems for an ordered field, a sum over
  `Fin n`, that `Fin n` has `n` elements in the sense of CARD-001, and
  the relation of `↑` to `natCast` of
  [Archimedean.lean](Aim/Algebra/Archimedean.lean), which starts from
  the project's natural numbers.
- **Decision (9 December 2026): the contract in layers; applied the same
  day (next entry).** Decided by the user: the addition and the multiplication
  become classes of their own, `NaturalNumberAddition` (the user's name)
  and `NaturalNumberMultiplication`, each holding its two defining
  equations, and `NaturalNumbers` extends the multiplication layer. The
  laws stay theorems delivered as instances. This supersedes "no further
  split now" of 3 December 2026. Design, the scratch check and the four
  points not settled (when it is applied, the file already named
  `NaturalNumberAddition.lean`, where `0`, `1` and the additive laws are
  declared, how proofs cite the equations):
  [the contract in layers](architecture/natural-numbers.md#the-contract-in-layers).
  Transcript of the conversation:
  [natural-number-addition-conversation.md](architecture/natural-number-addition-conversation.md).
  Done when the three classes are in
  [Interface/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean),
  the addition theorems assume only the addition layer, and `lake build`
  passes at the root and in `validation/mathlib`.
- **Progress (9 December 2026, later): the contract in layers is applied,
  by Claude on the user's instruction ("while you refactor"); the
  validation build is not confirmed.** The three classes are in
  [Interface/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean).
  `0`, `1`, the six laws of addition in
  [Theorems/Addition.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean),
  the certificate
  [AddCancelCommMonoid](Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
  and the statements about `addition N` assume `[NaturalNumberAddition N]`.
  The namespace `NaturalNumbers` exports the four equation names, so every
  existing citation stands and no proof was changed; the `LeanNat`
  certificate is unchanged. Three points were chosen by Claude and are
  open to the user's review (the file `Satisfies/NaturalNumberAddition.lean`
  keeps its name; where `0`, `1` and the laws sit; the export): see
  [the contract in layers](architecture/natural-numbers.md#applied-9-december-2026).
  Evidence: `lake build` at the root (199 jobs), the 13 files under
  `tests/`, `python scripts/check_conventions.py` and
  `python scripts/build_notation.py --check` pass; `#print axioms` shows
  none under `NaturalNumbers.add_comm`; `python scripts/proof_status.py`
  counts `NumberSystems` at 61 of 61 with no hole. Of the completion
  condition, the first two parts are met and the third is half met: the
  build in `validation/mathlib` fails on the import line of
  `AimMathlibValidation/NaturalNumbers.lean` with "`pushAttr` has already
  been used", the failure recorded under SET-001 on 7 December 2026, so
  the validation files were not compiled against the new classes. The
  names that file cites were checked in a scratch file without Mathlib.
  Still to do: fix the `pushAttr` clash and build the validation package.
- **The user returns to multiplication (10 December 2026):** "get the
  Multiplication certificate on N complete". This is the certificate part
  of stage 8: `zero_mul`, `succ_mul`, `mul_one`, `one_mul`, Theorems 29 to
  31 (`mul_comm`, `mul_add`, `mul_assoc`) and `add_mul`, their instances,
  and `CommSemiring N`. The eight proofs and the certificate were checked
  in a scratch file in that order, on `[NaturalNumberMultiplication N]`,
  with no axiom (notes Q116). Nothing is written under `Aim/`: there is no
  `Theorems/Multiplication.lean` yet. Theorems 32 to 36 are not part of
  this; they wait for the theorems about `<`.
  **Later the same day, on the user's instruction ("Create
  Multiplication.lean, add the boiler plate, wire it into the project"):**
  [Theorems/Multiplication.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Multiplication.lean)
  exists with its imports, module docstring and namespaces, and no
  declaration; the
  [aggregator](Aim/NumberSystems/NaturalNumbers/NaturalNumbersAggregator.lean)
  imports it. The eight statements, their proofs and the instances are the
  user's to write; the `CommSemiring` certificate file is not written.
  Evidence: `lake build Aim.NumberSystems.NaturalNumbers.NaturalNumbersAggregator`
  and `python scripts/check_conventions.py` pass.
  **Later again, on the user's instruction ("add the 8 multiplication
  statements to Multiplication.lean"):** the eight are stated by Claude,
  each with a proof hole for him: `zero_mul`, `succ_mul`, `mul_one`,
  `one_mul`, `mul_comm` (Theorem 29), `mul_add` (Theorem 30), `add_mul`
  and `mul_assoc` (Theorem 31). All eight were proved in a scratch file
  that morning and the proofs were compiled again before the statements
  went in; they rest on no axiom, so each is provable as stated. Not
  written, because not asked: the seven law instances and the
  `CommSemiring` certificate. Evidence: `lake build` (218 jobs) and
  `python scripts/check_conventions.py` pass; `python scripts/proof_status.py`
  counts 408 of 881 with a hole, `NumberSystems` 8 of 69.
  **The eight are proved** (seen at commit `c4138f5`, 10 December
  2026; the paragraph below records how): the file has no `sorry`, `lake build` (220 jobs) passes, and
  `#print axioms` reports for each of the eight that it depends on no
  axiom. Still open for NAT-001: the seven law instances and the
  `CommSemiring` certificate.
  **Later on 10 December, at the user's request to complete the remaining
  multiplication proofs:** all eight statements in
  [Multiplication.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Multiplication.lean)
  now have proofs. The law instances and `CommSemiring` certificate remain
  unwritten. Evidence: the module compiles with `lake env lean
  Aim/NumberSystems/NaturalNumbers/Theorems/Multiplication.lean`, and
  `python scripts/check_conventions.py` passes.
  **The instances and the certificate (10 December 2026), on the user's
  instruction ("add the 7 instances and the certificate to
  Multiplication.lean"):** written by Claude in that file. Each of
  `IsZeroMul`, `IsMulOne`, `IsOneMul`, `IsMulComm`, `IsMulAdd`, `IsAddMul`
  and `IsMulAssoc` follows its theorem, and the last declaration is
  `instance : CommSemiring N := { }` on `[NaturalNumberMultiplication N]`.
  The certificate is in the theorem file because he said so; the addition
  certificate is in `Satisfies/AddCancelCommMonoid.lean`, which this file
  now imports with `Aim/Algebra/Structures/Semiring.lean`. This closes the
  certificate part of stage 8 named above. Evidence: `lake build` (220
  jobs) and `check_conventions.py` pass; in scratch the certificate is
  found for `[NaturalNumbers N]`, its `*` and `1` are the contract's own
  by `rfl`, and `#print axioms` reports no axiom under it;
  `python scripts/proof_status.py` counts `NumberSystems` at 77 of 77 with
  no hole. Notes Q140.
  **Exponentiation (10 December 2026), on the user's instruction ("write
  the Exponentiation and cert for NaturalNumbers"):** written by Claude.
  The contract has a fourth layer, `NaturalNumberExponentiation N`, which
  extends the multiplication layer with `Pow N N` and the two equations
  `pow_base` (`a ^ 0 = 1`) and `pow_succ` (`a ^ succ b = a ^ b * a`);
  `NaturalNumbers N` now extends it
  ([Interface](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean)).
  The place of the class in the chain is Claude's reading and is recorded
  as such in the
  [design](architecture/natural-numbers.md#a-fourth-layer-exponentiation-10-december-2026).
  The certificate is the construction's: the
  [`LeanNat` certificate](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean)
  supplies `pow := Nat.pow` and proves both equations by `rfl`.
  [Theorems/Exponentiation.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean)
  states seven theorems, each with a proof hole for him: `pow_one`,
  `one_pow`, `zero_pow_succ`, `pow_add`, `mul_pow`, `pow_mul`, `pow_two`.
  All seven were proved in a scratch file against the contract as written,
  and `#print axioms` reports no axiom for them, so each is provable as
  stated. Evidence:
  `lake build Aim.NumberSystems.NumberSystemsAggregator Aim.Analysis.Calculus.CalculusAggregator`
  succeeds (57 jobs); `python scripts/check_conventions.py` passes (245
  files); `tests/NaturalNumbers.lean` compiles;
  `(2 : LeanNat) ^ (3 : LeanNat) = 8` by `rfl` in scratch;
  `python scripts/proof_status.py` counts `NumberSystems` at 78 of 85 with
  no hole. Not verified: the root `lake build`, which fails at line 98 of
  `Aim/Algebra/Arithmetic/Multiplication/Order.lean`, a file with
  changes of the user's not yet committed; the validation package. Notes
  Q144.
- **Consumers:** CARD-001 layers 2 and 3, ANA-001, the cast and the Archimedean
  property in [Archimedean.lean](Aim/Algebra/Archimedean.lean), and the
  construction of the integers (see [REL-003](#rel-003--equal-sums-and-the-construction-of-the-integers)).
- **Readings:** [number systems](Aim/NumberSystems/READINGS.MD).

## NAT-002 — Prove the certificate's computed equations by induction

- **Status:** deferred (asked for by the user on 4 December 2026, for
  later).
- **Scope:** three fields of the `LeanNat` certificate,
  [Satisfies/NaturalNumbers.lean](Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean):
  `add_succ`, `mul_base` and `mul_succ`. The user closed each with `rfl`
  and wants a proof by induction in its place, as `add_base` has. A learner
  exercise: the proofs are the user's to write.
- **Completion condition:** each of the three fields is proved by
  `induction` on a variable, and the file builds with no `sorry`.
- **Revisit trigger:** step L2 of NAT-001 is proved, or the user asks
  sooner. (The trigger is a suggestion; the user said only "later".)
- **Note:** the three equations are the defining clauses of `Nat.add` and
  `Nat.mul`, so each case of such an induction closes by computation and
  does not use the induction hypothesis. The statements where induction is
  needed are the ones with the recursion on the other side: `0 + a = a`,
  `succ a + b = succ (a + b)`, `0 * a = 0` and `succ a * b = a * b + b`.
  Landau's forms of the first two, `1 + y = succ y` and
  `succ x + y = succ (x + y)`, are proved in step L2 of NAT-001 on `W`.
  The zero-based forms wait for the zero-based arithmetic, which since
  4 December 2026 is not on the Landau track.

## NAT-003 — Divisibility, primes and division with a remainder, after Olmsted

- **Status:** done (15 December 2026). The definitions are written and the
  theorems are stated; the proofs are learner exercises, tracked by
  `sorry`.
- **Asked for:** by the user on 15 December 2026: "Just get div properly
  introduced", with a list of definitions and theorems that is Olmsted,
  *The Real Number System*, §401 to §403; then "We also need finite, and
  infinite sequences of N, arithmetic, geometric sequences/series"
  (§313 and §314); then, of the GCD and the LCM, that they may be needed
  (§408).
- **Completion condition:** each definition and theorem of the list is
  written or stated under `Aim/`, `lake build` passes, and a file under
  `tests/` uses each definition. Met.
- **Files:**
  - [Aim/Algebra/Divisibility.lean](Aim/Algebra/Divisibility.lean): `∣`,
    `dvd_def`, `IsDivisor`, `IsFactor`, `IsMultiple`, `Even`, `Odd`.
  - [Aim/Algebra/Theorems/Divisibility.lean](Aim/Algebra/Theorems/Divisibility.lean):
    the laws of `∣`, each on the lowest structure that has its laws
    (14 statements).
  - [Theorems/WellOrdering.lean](Aim/NumberSystems/NaturalNumbers/Theorems/WellOrdering.lean):
    every non-empty set of natural numbers has a least element
    (1 statement). Not on the user's list; Olmsted's proofs cite it.
  - [Theorems/Divisibility.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Divisibility.lean):
    §401, `Composite`, `Prime`, the least divisor, a prime divisor,
    infinitely many primes, a product of primes (14 statements).
  - [Theorems/LowestTerms.lean](Aim/NumberSystems/NaturalNumbers/Theorems/LowestTerms.lean):
    §402, `Coprime`, `RelativelyPrime`, `InLowestTerms` (4 statements).
  - [Theorems/Division.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Division.lean):
    §403, the Archimedean property, `IsQuotientRemainder`, `IsQuotient`,
    `IsRemainder`, the Fundamental Theorem of Euclid, even or odd
    (6 statements).
  - [Theorems/GCD.lean](Aim/NumberSystems/NaturalNumbers/Theorems/GCD.lean):
    §408, `IsGCD`, `IsLCM` (7 statements).
  - [Sequences/FiniteSequences.lean](Aim/Sequences/FiniteSequences.lean):
    §313, `FiniteSequence`, `Sequence.firstTerms`.
  - [Sequences/PartialSums.lean](Aim/Sequences/PartialSums.lean):
    `Sequence.partialSum`, `Sequence.partialProd` and their four equations,
    proved.
  - [Sequences/Progressions.lean](Aim/Sequences/Progressions.lean):
    §314, `Sequence.IsArithmetic`, `Sequence.IsGeometric`, the two sum
    theorems (6 statements).
  - [tests/Divisibility.lean](tests/Divisibility.lean).
- **Evidence (15 December 2026):** `lake build` passes (276 jobs); the 18
  files under `tests/` compile; `check_conventions.py` passes (301 files);
  the validation project builds (465 jobs). 52 statements are open. Nine
  declarations are proved: `dvd_def`, the four equations of the sum and the
  product, and their private helpers.
- **Not decided** (none is a commitment):
  1. Functions in place of predicates: `/` and `%` on the natural numbers,
     `gcd`, `lcm`, and the least divisor (`Nat.minFac` in Mathlib). Each
     would be chosen from an existence theorem whose proof is open, or
     computed by the construction.
  2. Arithmetic and geometric sequences in an ordered field, as Olmsted
     states them. They need the laws of `natCast` and a power of a field
     element with an exponent in `N`.
  3. "The set of primes is infinite" with `Set.Infinite` (CARD-001).
  4. A module under `validation/mathlib` that these definitions agree with
     Mathlib's `Nat.Prime`, `Nat.Coprime`, `Nat.gcd` and `Nat.lcm`.
  5. Olmsted §404 (a prime that divides a product), §405 to §407 (unique
     factorization, the Euclidean algorithm). The user: "I think we dont
     have to go further."
- **Depends on:** `partialSum` and `partialProd` are built with `recurse`,
  so their equations depend on the recursion theorem of
  [Recursion.lean](Aim/PeanoSystem/Theorems/Recursion.lean), whose proof is
  open (IND-001).

## ALG-001 — The algebra hooked up to the number systems

- **Reading:** study the structures as each number system is built,
  starting with [the algebra of the natural numbers](Aim/Algebra/READINGS.MD#algebra-of-the-natural-numbers).
- **Status:** active (direction given by the user on 4 December 2026; the
  additive layer and the order layer were hooked up the same day on his
  instruction, and the rest is deferred with the trigger below).
- **Progress (4 December 2026): the order certificate.**
  [Satisfies/TotalOrder.lean](Aim/NumberSystems/NaturalNumbers/Satisfies/TotalOrder.lean)
  declares any system of natural numbers a `TotalOrder`, with no field
  written by hand; four laws are instances in
  [Theorems/Ordering.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Ordering.lean)
  and the law for `<` is an instance in the contract. The same file gives
  the instance of `IsAddLEAddRight`, which no bundle below `OrderedField`
  contains. [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean) checks
  that `PartialOrder` and `Preorder` follow, that the `≤` and `<` of the
  bundle are the contract's, that `if a ≤ b`, `max` and `min` are
  accepted on any system, that the order computes on `LeanNat`, and that
  the short names of the order laws and `le_max_left` apply to the
  natural numbers. The certificate has no `sorry` of its own and is as
  proved as the theorems it rests on, which were open on that day and
  are proved as of 5 December 2026 (NAT-001, order of work, step 3). With
  this the
  natural numbers have the highest bundle that exists for `+` and the
  highest that exists for `≤`. The completion condition is not met while
  the theorems cited are open. Not written: anything for `*`
  (`CommSemiring` needs eight more theorems), and a bundle that joins `+`
  and `≤`.
- **Progress (4 December 2026): the additive certificate.**
  [Satisfies/AddCancelCommMonoid.lean](Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
  declares any system of natural numbers an `AddCancelCommMonoid`, with no
  field written by hand; the six laws are instances, five in
  [Theorems/Addition.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean)
  and one in the contract. [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean)
  checks that the bundles under it follow, that the `+` and `0` of the
  bundle are the contract's, that a statement proved for a bundle applies
  to the natural numbers, that `ac_rfl` works, and that `LeanNat` has the
  bundle. The certificate has no `sorry` of its own and is as proved as
  the six theorems it rests on, which were open on that day. They are
  proved as of 5 December 2026 (order of work, step 2).
- **Progress (8 December 2026): the general laws of the addition, in one
  file.** At the user's request,
  [Satisfies/NaturalNumberAddition.lean](Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean)
  states the general laws of a binary operation for `addition N`:
  associative, commutative, `0` a left identity, a right identity and the
  identity, an identity exists, and the two statements of the operation
  certificate. Each is one line from an instance already present and a
  joining theorem of
  [Theorems/BinaryOperation.lean](Aim/Algebra/Theorems/BinaryOperation.lean);
  all eight are proved. [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean)
  checks that `LeanNat` has them. Not stated: cancellation, for which no
  general law of a binary operation is defined, and anything for `*`.
- **Progress (8 December 2026): the group bundles.** The user chose
  "Group bundles" as the first part of the rework of the algebra
  structures. [Structures/Group.lean](Aim/Algebra/Structures/Group.lean)
  has `AddGroup`, `AddCommGroup`, `Group` and `CommGroup`, each by
  `extends`; an abelian group extends the group and the commutative
  monoid. [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean) has three
  new law classes: `IsNegAdd` (`-a + a = 0`), and `IsMulInv` and
  `IsInvMul` (the inverse of every element, for `*`).
  [Theorems/Operation.lean](Aim/Algebra/Theorems/Operation.lean) gives the
  left inverse from the right inverse and commutativity, as an instance,
  for `+` (by the existing `neg_add`) and for `*` (by the new `inv_mul`,
  proved). No statement was added with a proof hole.
  [tests/Algebra.lean](tests/Algebra.lean) inhabits `AddCommGroup` and
  `CommGroup`, checks that the bundles under each follow and that the two
  paths to the monoid agree, and builds `AddCommGroup` from a field and
  `AddCancelCommMonoid` from an abelian group with no law filled in.
  Evidence: `lake build`, `tests/Algebra.lean` and the conventions check
  pass. Decided by the user the same day ("Yes, declare it"): a field is
  a declared instance of `AddCommGroup`, in
  [Theorems/Field.lean](Aim/Algebra/Theorems/Field.lean), with no law
  written by hand; the tests check that it is found, that the `+` and
  `-a` are the field's own, and that a statement made for
  `[AddCommGroup X]` applies to a field by `exact` and by `rw`. Not
  decided, and not written: an instance that gives an abelian group
  `AddCancelCommMonoid`; `Sub` and `Div` for a group; the short name
  `neg_add` asking only for `IsNegAdd` (finding E-01); cancellation in a
  group that is not commutative; ring, commutative ring and integral
  domain.
- **Design feedback:** [Algebra/ERRATA.md](Aim/Algebra/ERRATA.md), given
  by the user on 4 December 2026; it authorizes nothing. Its finding E-01
  was checked against the natural numbers that day. In the namespace
  `Aim`, the short name `add_left_cancel` is the theorem of
  [Theorems/Operation.lean](Aim/Algebra/Theorems/Operation.lean), which
  asks for negation, so it fails on the natural numbers, also after
  `open NaturalNumbers`; `IsAddLeftCancel.add_left_cancel` and
  `NaturalNumbers.add_left_cancel` work. The short names `zero_add` and
  `add_zero` work on the natural numbers through commutativity. With
  E-01 corrected, the short names would reach the natural numbers through
  the law instances.
- **Progress (4 December 2026, later): E-01 corrected for addition
  only**, on the user's instruction, to keep the change small. In
  [Theorems/Operation.lean](Aim/Algebra/Theorems/Operation.lean) the short
  names `add_zero`, `zero_add`, `add_left_cancel` and `add_right_cancel`
  ask only for their law class; the derivations are
  `add_zero_of_add_comm`, `add_left_cancel_of_add_neg` and
  `add_right_cancel_of_add_neg`, with their proofs unchanged, and the
  instances cite them. Evidence: `lake build`, every file under `tests/`
  and the flashcard examples pass; the short names now apply to the
  natural numbers, also for cancellation. Not done: `mul_one`, `add_mul`
  and findings E-02 to E-04.
- **Comparison errata:** [algebraic operations review](Aim/Algebra/ERRATA.md)
  (4 December 2026) records API limitations, missing statement families and
  intentional differences from Mathlib. Recommendations only; this item's
  scope, status and revisit trigger are unchanged.
- **Scope:** the certificates that connect a number system to the
  algebra. The natural numbers satisfy the highest bundle their proved
  theorems allow, and each bundle satisfies the bundles below it, so that
  one certificate at the top supplies the rest. With it, the laws that are
  still missing for a side or for an inverse, and the laws stated for an
  operation and an element in general. The user expects this to drive
  changes to the algebra, which is why it comes before analysis.
- **Completion condition:** the natural numbers, with `+` and `≤`, have
  an instance of the highest bundle that exists for that much, proved by
  citing their theorems; every lower bundle follows with no instance
  written by hand; a file under `tests/` shows it; and no stub is added
  that this does not need.
- **Revisit trigger:** the user says the proof side has caught up, and
  steps 1 to 3 of the order of work in NAT-001 are proved.
- **What exists (4 December 2026).**
  [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean) has both sides
  of the identity laws, the absorbing laws, the distributive laws and the
  cancellation laws. [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean)
  and [Structures/Semiring.lean](Aim/Algebra/Structures/Semiring.lean)
  build each bundle by `extends`, so an instance of a bundle already gives
  the bundles under it. A field has each law by an instance, and
  [tests/Algebra.lean](tests/Algebra.lean) derives `CommSemiring` and
  `AddCancelCommMonoid` for any field.
- **What is missing.** The proofs of the theorems the two certificates
  cite, and a certificate for `*`. The inverse laws on the other side were
  added on 8 December 2026 (Progress above), and a field's inverse on the
  left, `a ≠ 0 → a⁻¹ * a = 1`, is still a lemma and not a class. A bundle that has an order:
  [Laws/Ordered.lean](Aim/Algebra/Laws/Ordered.lean) has two laws and no
  bundle below `OrderedField`. Of the laws for an arbitrary operation and
  element (track A of SET-001), the identity, the absorbing element and
  distributivity were written on 8 December 2026 (see SET-001); the
  inverse and cancellation laws are not. The natural numbers have a file
  that states the general laws of their `+` by name (Progress, 8 December
  2026); no number system has one for `*`.
- **Dependencies:** NAT-001 for the theorems; SET-001 track A for the
  general laws.
- **Audit (4 December 2026), asked for by the user before addition.**
  What addition and the order on the natural numbers cite is present and
  has no proof hole: the contract, Axiom 5 for a set, the membership
  lemmas, [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean),
  [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean), and the
  order classes up to
  [TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean). The imports have no
  cycle: the laws import nothing, the bundles import the laws, and the
  contract imports the laws and not the bundles. Run end to end in a
  scratch file against the repository, none of it added: from the
  contract and induction, `0 + a = a`, `succ a + b = succ (a + b)`,
  associativity, commutativity and both cancellations; each as one law
  instance; `AddCancelCommMonoid N` with no field written by hand, and the
  bundles under it by inference; the `+` and `0` inside the bundle equal
  to the contract's by `rfl`; a lemma proved for `AddCommMonoid` applied
  to the natural numbers and to `LeanNat` by `rw`; and `≤` and `<` defined
  from `+` as an instance of `Preorder`. Not run: `PartialOrder` and
  `TotalOrder`, which need Landau's Theorems 10 to 17. Both were run
  later the same day, when the order was written (Progress above).
- **The user's aim (4 December 2026).** The natural numbers are
  `(N, +, *, <, ≤)`, the order carried by the contract. Every algebraic
  structure they satisfy is certified, with `sorry` allowed in the
  theorems, and each structure is certified to satisfy the structures
  under it. Checked in a scratch file the same day:
  - Bundle to bundle already holds wherever one bundle `extends` another,
    with nothing to state: `AddCancelCommMonoid` gives `AddCommMonoid`,
    `AddMonoid`, `AddSemigroup` and both cancellation laws; `CommSemiring`
    gives `AddCommMonoid`, `CommMonoid` and `Monoid`.
  - Two links do not hold. A field has every law of `CommSemiring` and of
    `AddCancelCommMonoid`, and [tests/Algebra.lean](tests/Algebra.lean)
    builds both from a field with no field filled in, but neither is a
    declared instance, so a lemma proved for `CommSemiring` does not apply
    to a field. (Since 8 December 2026 a field is a declared
    `AddCommGroup`; `CommSemiring` and `AddCancelCommMonoid` are still
    not declared.) And a monoid written with `+` is not a monoid written with
    `*`: the two hierarchies are separate classes, and joining them is the
    question of laws for an arbitrary operation.
  - The stub pattern works: the numbered theorems carry the `sorry`, each
    law instance cites one theorem, and the bundle instance has no field
    written by hand and no `sorry` of its own.
  - A bundle with an order under `OrderedField` can be written as
    `CommSemiring`, `TotalOrder`, `IsAddLEAddRight` and `IsMulPos`, and an
    ordered field is an instance of it with no field filled in.
  - The count of theorems to state for the whole of it: 5 for `+`, 5 for
    the order, 1 or 2 joining `+` and the order, and 8 for `*`.

  The user chose the `+` layer only, and it is written (Progress above).
  The order layer was to follow when `+` is proved; the user asked for it
  the same day, before that, and it is written. `*` is not.
- **Gaps the audit found.** None stops addition.
  1. No bundle joins `+` and `≤`. Only the law `IsAddLEAddRight` exists,
     for `≤` and for the right side; nothing for `<`.
  2. `Preorder` asks for `a < b ↔ a ≤ b ∧ ¬ b ≤ a`. Landau does not number
     that statement, and it needs the added lemma that `a + b = 0` gives
     `b = 0`. Closed for the natural numbers the same day: the statement
     is a field of the contract, so no theorem is needed for it. The
     lemma is still used, inside the proof of `le_antisymm`.
  3. `CommSemiring` and `Monoid` contain `One`. Closed the same day:
     the contract has a `One` instance, `succ 0`.
  4. No form is fixed for "exactly one of three", which Landau's
     Theorems 9 and 10 state.
     [PositiveCone.lean](Aim/Algebra/Theorems/PositiveCone.lean) writes
     it as a disjunction of three conjunctions.
  5. Nothing is named for a set closed under an operation, and the laws
     for an arbitrary operation are not written. Neither is needed on a
     type, where `+` is a function from `N` and `N` to `N`; both are
     needed for a construction on a carrier set.
  6. The order uses Lean's `≤` and `<` with law classes, not the
     project's `Relation`. No theorem connects the two.

## ALG-003 — Split ordered-field theorems by topic

- **Status:** done (6 December 2026).
- **Completion condition:** replace the monolithic theorem file with topic
  modules, rewire consumers and source links, and build the algebra target.
- **Evidence:** [OrderedFieldAggregator](Aim/Algebra/Theorems/OrderedField/OrderedFieldAggregator.lean)
  imports Addition, Negation, Subtraction, Multiplication, Signs, Inverse,
  Division and Halves. Existing mathematical statements and proof holes
  are preserved. The [worklist](Aim/Algebra/OrderedField_Lemmas.md) links
  each topic; flashcard sources and their schema use the new paths.
  Follow-up: smoke tests are now named evaluation lemmas in
  [MinMax.lean](Aim/OrderTheory/MinMax.lean) and
  [AbsoluteValue.lean](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean), with
  `add_add_rev` in [Operation.lean](Aim/Algebra/Theorems/Operation.lean).
  Redundant associativity, reflexivity, and decidability checks were removed
  in favor of the existing law, `le_refl`, and comparison instance.
  The algebra modules compile and conventions checks pass. The full build
  is blocked by the existing unfinished `dist_self` proof in
  [Metric.lean](Aim/MetricSpaces/Metric/Metric.lean), not by the split.
- **Added on 7 December 2026, for parity with Mathlib on strict order:**
  68 statements with open proofs, placed by topic. In the ordered-field
  folder: the new file
  [AdditionSigns.lean](Aim/Algebra/Arithmetic/Addition/Signs.lean)
  (it sits between Addition and Negation in the import chain) and further
  statements in Addition, Negation, Subtraction, Multiplication, Signs,
  Division and Halves. In order theory:
  [Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean),
  [PartialOrder.lean](Aim/OrderTheory/Orders/PartialOrder.lean),
  [TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean) and the new file
  [MinMaxComparisons.lean](Aim/OrderTheory/MinMaxComparisons.lean). Four in
  [AbsoluteValue.lean](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean). Ten
  lemmas were renamed to the names the pinned Mathlib uses
  (`not_le_of_gt`, `not_lt_of_ge`, `div_le_div_iff_of_pos_right`,
  `div_lt_div_iff_of_pos_right`, `div_le_iff₀`, `div_lt_iff₀`,
  `le_div_iff₀`, `lt_div_iff₀`, `inv_pos_of_pos`, `neg_nonpos`). The old
  `inv_neg` is now `inv_neg_of_neg`: Mathlib has no one-way lemma for it,
  and its `inv_neg` is the different statement `(-a)⁻¹ = -a⁻¹`, so the name
  follows `inv_pos_of_pos`. The whole project builds. The order of
  work for the folder is
  [WORK_ORDER.md](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md); the
  older [worklist](Aim/Algebra/OrderedField_Lemmas.md), the reference sheet
  and the flashcard coverage do not list the added statements.
- **Checked on 10 December 2026, for `Multiplication.lean` and
  `AbsoluteValue.lean` only:** the 22 open statements in those two files
  were proved in scratch in file order. They rest on six open lemmas
  outside the two files: `lt_of_le_not_ge`
  ([Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean)), `neg_le_neg` and
  `neg_pos` (Negation), `sub_pos`, `sub_lt_iff_lt_add` and
  `lt_sub_iff_add_lt` (Subtraction). So those six are enough ahead of the
  two files; the whole of Addition, Negation and Subtraction is not. Two
  proofs must avoid a circle: `neg_le_neg` not from `neg_lt_neg`, and
  `neg_pos` not from `neg_pos_of_neg`, because the proved ones cite them.
  Notes Q116. `WORK_ORDER.md` is unchanged.
- **Later on 10 December, at the user's request to finish
  `AdditionSigns.lean`:** all eight addition-sign lemmas have proofs. The
  module compiles and `python scripts/check_conventions.py` passes.

## ALG-002 — Absolute value below an ordered field

- **Status:** active (raised by the user on 6 December 2026: "They don't
  need an ordered field do they? like abs works on integers"; recorded on
  his instruction the same day: "We will eventually hit the need for it").
- **Done in part, 27 December 2026.** `abs` is defined for
  `[AddGroup X] [LinearOrder X]` in
  [AbsoluteValue/AbsoluteValue.lean](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean).
  45 lemmas ask for `[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]`,
  7 for `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` and 3 for
  `[OrderedField F]`. An ordered field has all of them with no instance
  written, and `tests/Algebra.lean` applies `abs_add_le` and `abs_abs` to
  an ordered abelian group. What keeps this open against the completion
  condition: `le_abs_self`, `neg_le_abs`, `abs_le_of_le_of_neg_le` and
  `abs_neg` ask for the ordered group, where the scope below names a total
  order with negation, a structure the ladder does not have.
  `eq_of_forall_pos_abs_sub_lt` is stated for the ordered group: with
  `ε = |x - y|` it needs no halving. `eq_of_abs_sub_le_all` stays with the
  ordered field; it is false in the integers.
- **State on 6 December 2026:** `abs` is defined for `[OrderedField F]` in
  [Structures/Field.lean](Aim/Algebra/Structures/Field.lean), and every
  statement in
  [Theorems/AbsoluteValue.lean](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean)
  assumes the same. So do the order lemmas their proofs cite, in
  [Theorems/OrderedField/OrderedFieldAggregator.lean](Aim/Algebra/Theorems/OrderedField/OrderedFieldAggregator.lean). No
  ordered class exists between `TotalOrder` and `OrderedField` (ALG-001,
  gap 1), and the project has no integers.
- **Scope:** state `abs` and its lemmas with the weakest hypothesis each
  needs. Claude's reading of the standard proofs, not compiled:
  - a total order and negation: the definition `abs x = max x (-x)`,
    `le_abs_self`, `neg_le_abs_self`, `abs_le_of_le_of_neg_le`, and
    `abs_neg` (which also needs `-(-x) = x`);
  - an ordered additive group (`+`, `0`, `-x`, and `a ≤ b → a + c ≤ b + c`):
    `abs_of_nonneg`, `abs_of_neg`, `abs_zero`, `abs_nonneg`,
    `abs_eq_zero_iff`, `abs_sub_comm`, `abs_le_iff`, `abs_lt_iff`,
    `abs_sub_lt_iff`, `abs_add_le`, `abs_abs_sub_abs_le_abs_sub`;
  - an ordered ring: `abs_mul`.

  Not in scope: `eq_of_forall_pos_abs_sub_lt`, whose usual proof halves
  `ε` and stays with the ordered field.
- **Completion condition:** `abs` and each statement above assume only the
  class named for it; an ordered field is an instance of those classes
  with no field written by hand, so the statements still apply to an
  ordered field under their short names; and a file under `tests/` applies
  one of them to a structure that is not a field.
- **Revisit trigger:** the integers, or another ordered ring that is not a
  field, are declared or constructed and a statement about them needs
  `abs`; or ALG-001 adds a bundle that joins `+` and `≤`.
- **Dependencies:** ALG-001, gap 1 (the bundle that joins `+` and `≤`).
  The order lemmas the proofs cite would be restated with the same weaker
  hypothesis; they are steps 4, 13 and 14 of the order of work in ANA-001.

## ALG-004 — The inverse at zero, and what an isomorphism of fields must preserve

- **Status:** deferred (the user, 12 December 2026: "Add all three", after
  a pasted review of the repository).
- **The point:** [Field.lean](Aim/Algebra/Structures/Field.lean) supplies
  `x⁻¹` for every `x` and asks for the inverse law only for `x ≠ 0`, so
  `0⁻¹` is left free. This is intentional and recorded as E-05 in
  [ERRATA.md](Aim/Algebra/ERRATA.md). A consequence not recorded there:
  two constructions that satisfy `CompleteOrderedField` can differ in
  `0⁻¹`, and then no bijection that preserves `⁻¹` at every element joins
  them, since it would send `0⁻¹` of one to `0⁻¹` of the other.
- **Why it matters:** `AGENTS.md` asks that the constructions of the real
  numbers (Dedekind cuts, Cauchy sequences, nested intervals) be related
  by proved isomorphisms.
- **Completion condition:** a decision recorded here and in E-05 among:
  add `0⁻¹ = 0` to the contract, as Mathlib does; define the inverse only
  on nonzero elements; or keep the contract and state that an isomorphism
  of fields preserves `⁻¹` only at nonzero elements. The definition of an
  isomorphism of fields, when written, follows the decision.
- **Revisit trigger:** the first definition of an isomorphism between two
  fields or ordered fields, or the first second construction of the real
  numbers, whichever comes first.
- **State today:** no isomorphism of fields is defined under `Aim/`, so
  nothing is wrong yet.
- **Context:** working notes, [Q246](Aim/Topology/Topology/NOTES.md).

## ALG-005 — Arithmetic lemmas filed by law and by rung

- **Status:** active. Planned on 15 December 2026 ("Ok, We will fix this
  today. But do it smartly. Develop a design with an example ... Lets plan
  first"); steps 1 to 3 of the design's order of work were written the
  same day on his word ("Yes, write them"). Step 4 is done for two of its
  six places, `Addition/` and `Subtraction/`, on his word the same day
  ("Yes, change them"). The rest of step 4, and steps 5 and 6, are not
  started and not authorized.
- **Done in part, step 4 (15 December 2026):** the 117 lemmas of
  [Addition/](Aim/Algebra/Arithmetic/Addition/AdditionAggregator.lean)
  and [Subtraction/](Aim/Algebra/Arithmetic/Subtraction/SubtractionAggregator.lean),
  and the two rule sections of their `Rules.lean` files, no longer ask
  `{F : Type u} [OrderedField F]`. The binders are the design's:
  `Addition/` (52 lemmas) asks
  `{X : Type u} [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]`,
  and `Subtraction/` (65 lemmas) asks
  `{X : Type u} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]`.
  - *Proofs.* Three citations in `Addition.lean` renamed from
    `IsAddLEAddLeft.add_le_add_left` to
    `IsOrderedAddMonoid.add_le_add_left`. `Addition.lean` imports the
    certificate `Satisfies/IsOrderedAddMonoid.lean`. Five proofs of his
    in `Addition.lean` added `-c` to both sides, which a monoid does not
    have, and were replaced by proofs that cancel `c`, on his word
    ("Lower it"): `le_of_add_le_add_right`, `le_of_add_le_add_left`,
    `lt_of_add_lt_add_right`, `lt_of_add_lt_add_left` in full, and eight
    lines of `add_lt_add_right`. His proofs are in commit `bf2d607`.
  - *The natural numbers have the lemmas of `Addition/`*: seven checks in
    [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean).
  - *Evidence.* `lake build` passes (276 jobs); the 18 files under
    `tests/` compile; `check_conventions.py`, the notation check and the
    flashcard validator pass. In scratch: the tactics work at the new
    rungs, and an ordered abelian group, an ordered field and
    `[CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]` reach the
    lemmas. `lt_of_add_lt_add_right`, `lt_of_add_lt_add_left` and
    `add_lt_add_iff_right` no longer rest on `sorryAx`. Not run: the
    validation project against Mathlib.
  - *Not done in step 4:* `Operation.lean`, `AbsoluteValue/`,
    `Field.lean`, `Multiplication/`.
- **Done, steps 1 to 3 (15 December 2026):**
  - *Law names.* In [Theorems/Operation.lean](Aim/Algebra/Theorems/Operation.lean):
    the short names `add_assoc`, `add_comm`, `mul_assoc`, `mul_comm`,
    `one_mul`, `mul_add`, `add_neg_cancel`, `mul_inv_cancel₀`; ERRATA E-01
    finished for `neg_add_cancel`, `mul_one`, `add_mul`; three laws and
    their classes renamed to Mathlib's lemma names:
    `IsAddNegCancel.add_neg_cancel` (was `IsAddNeg.add_neg`),
    `IsNegAddCancel.neg_add_cancel` (was `IsNegAdd.neg_add`),
    `IsAddLEAddLeft.add_le_add_left` (was
    `IsAddLEAddRight.add_le_add_right`). The classes were renamed on his
    word: "Make the names match correctly. Like IsAddNegCancel etc is
    fine. Change the names and citations and flashcards." 138 citations in
    30 files, name only. Entries of this backlog dated before
    15 December 2026, and the working notes, keep the old names.
  - *Classes.* `CommRing` ([Structures/Ring.lean](Aim/Algebra/Structures/Ring.lean));
    `LinearOrder` ([Orders/LinearOrder.lean](Aim/OrderTheory/Orders/LinearOrder.lean));
    the three mixins ([Structures/Ordered.lean](Aim/Algebra/Structures/Ordered.lean)).
  - *Certificates.* An abelian group has cancellation
    ([Theorems/Group.lean](Aim/Algebra/Theorems/Group.lean)); the converse
    law from cancellation ([Theorems/Ordered.lean](Aim/Algebra/Theorems/Ordered.lean));
    a field is a `CommRing`; an ordered field is a `LinearOrder`, an
    `IsOrderedAddMonoid` and an `IsStrictOrderedRing`
    (`OrderedField/Satisfies/`, removed later on 27 December 2026: the
    three are parents of `OrderedField` now);
    the natural numbers are a `LinearOrder` and an `IsOrderedAddMonoid`
    (`NaturalNumbers/Satisfies/`).
  - *`Sub` at the group.* Defined once in
    [Structures/Group.lean](Aim/Algebra/Structures/Group.lean); the
    field's own removed; the field's certificate that it is an abelian
    group moved to [Structures/Field.lean](Aim/Algebra/Structures/Field.lean).
  - *Evidence.* `lake build` passes (266 jobs); the 17 files under
    `tests/` compile, with new checks in `tests/Algebra.lean` and
    `tests/NaturalNumbers.lean`; `check_conventions.py`, the notation
    check and the flashcard validator pass; the validation project builds.
    No `sorry` added; no proof edited beyond the renamed citations.
  - *Differs from the design as agreed:* `IsStrictOrderedRing` also asks
    `0 ≠ 1` (Mathlib's `Nontrivial`), so the natural numbers need three
    theorems, not two; the mixins are in `Structures/`, not `Laws/`.
  - *Not fully proved:* the certificate that an ordered field is an
    `IsStrictOrderedRing` rests on `sorryAx`, through `sub_pos` and
    `mul_self_nonneg`, which are open exercises.
- **Done in part, step 4 (27 December 2026):** his word, of
  `add_add_add_comm`: "This would require an additive associative commutative
  magma", and then "Add AddCommSemigroup". The class
  `AddCommSemigroup` is in [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean),
  with an instance from `AddCommMonoid`. Four lemmas of
  [Basic.lean](Aim/Algebra/Arithmetic/Addition/Basic.lean) ask for it in
  place of `[Add R] [IsAddAssoc R] [IsAddComm R]`: `add_add_rev` (proved)
  and `add_left_comm`, `add_right_comm`, `add_add_add_comm` (open). No
  proof was edited. `lake build` passes (400 jobs); checks in
  [tests/Algebra.lean](tests/Algebra.lean) and
  [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean).
  Then, on his word ("Restate the rest of Basic.lean and Cancellation.lean;
  leave Operation.lean"), four more: `zero_unique` asks
  `[Add R] [Zero R] [IsAddZero R]` and `zero_unique_right` asks
  `[Add R] [Zero R] [IsZeroAdd R]` (both proved, proofs unchanged);
  `add_left_inj` asks `[Add R] [IsAddRightCancel R]` and `add_right_inj`
  asks `[Add R] [IsAddLeftCancel R]` (both open) in
  [Cancellation.lean](Aim/Algebra/Arithmetic/Addition/Cancellation.lean).
  A lemma that needs one law asks for the magma and that law. The three
  derivations (`add_zero_of_add_comm`, `add_left_cancel_of_add_neg`,
  `add_right_cancel_of_add_neg`) keep their lists, as the design says.
  Still listing laws one by one:
  [Operation.lean](Aim/Algebra/Theorems/Operation.lean), left at his word.
  Notes Q641 to Q643.
- **Done in part, step 5 (27 December 2026), the ladder:** his words: "We
  should use the weakest structure that we can to prove something", "Build
  the ladder", and "We will use Bourbaki names (with an Abbrev and comment
  to the mathlib name), but keep things in the proper namespaces so they
  don't clash in validation/".
  - *Classes:* [Structures/Magma.lean](Aim/Algebra/Structures/Magma.lean)
    has `AddCommMagma`, `AddAssocMagma`, `AddCommAssocMagma`,
    `AddUnitalMagma` and the four written with `*`.
    [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean) builds
    `AddMonoid` and `AddCommMonoid` (and `Monoid`, `CommMonoid`) from them
    by `extends`. The instance from `AddCommMonoid` to the commutative
    semigroup is removed; `extends` gives it.
  - *Mathlib's names:* `AddSemigroup`, `AddCommSemigroup`, `AddZeroClass`,
    `Semigroup`, `CommSemigroup`, `MulOneClass` are `abbrev`s in
    `namespace Aim`. Projections exist under Bourbaki's name only
    (`AddAssocMagma.toAdd`).
  - *Lemmas restated, no proof edited:* `add_eq_iff_swap` asks
    `[AddCommMagma X]`; `zero_unique` and `zero_unique_right` ask
    `[AddUnitalMagma R]`; the four rearrangement lemmas ask
    `[AddCommAssocMagma R]`; `eq_zero_of_isIdentity` in
    [Properties.lean](Aim/Algebra/Arithmetic/Addition/Properties.lean) asks
    `[AddUnitalMagma X]`; `add_neg_cancel_comm_assoc` in
    [Rules.lean](Aim/Algebra/Arithmetic/Addition/Rules.lean) asks
    `[AddCommGroup X]`. Cancellation lemmas keep
    `[Add R] [IsAddRightCancel R]`: a property beside the ladder.
  - *Multiplication, on his word ("Restate the lemmas of
    Arithmetic/Multiplication over the ladder; leave Operation.lean"):* the
    folder has 13 theorems, all in
    [Properties.lean](Aim/Algebra/Arithmetic/Multiplication/Properties.lean),
    and 10 are bridges about one law class, which stay. Three were
    restated, no proof edited: `eq_one_of_isIdentity` asks
    `[UnitalMagma X]`; `eq_zero_of_isAbsorbing` asks
    `[MagmaWithZero X]`; `not_isAbsorbing_one` asks
    `[MagmaWithZero X] [One X] [IsZeroNeOne X]`.
  - *Magma with zero, on his word ("Add the class"):* `MagmaWithZero` in
    [Structures/Magma.lean](Aim/Algebra/Structures/Magma.lean) is `*`, `0`
    and `IsMulAbsorbing`, with the `abbrev` `MulZeroClass` for Mathlib's
    name. Bourbaki has no name for it; the name follows `MonoidWithZero`.
    `CommSemiring` in
    [Structures/Semiring.lean](Aim/Algebra/Structures/Semiring.lean) now
    extends it in place of `IsMulAbsorbing`, so a commutative ring, a field
    and the natural numbers are magmas with zero with nothing more
    written. Notes Q647.
  - *Operation.lean, on his word ("Restate its derived lemmas over the
    ladder and fix what breaks"):* 57 derived lemmas of
    [Operation.lean](Aim/Algebra/Theorems/Operation.lean) restated, no
    proof edited. 29 ask `[AddGroup R]`, 15 `[AddCommGroup R]`, 2
    `[UnitalMagma R]`, 11 a commutative magma or monoid with
    `[Zero R] [Inv R] [IsMulInvCancel R]` beside it. The 12 laws and 4
    derivations keep their classes. Nothing downstream broke. Notes Q648.
  - *Open from that step:* five lemmas hold in any group and sit at
    `[AddCommGroup R]` because the written proof commutes
    (`eq_neg_of_add_eq_zero_right`, `neg_neg`, `neg_eq_iff_eq_neg`,
    `add_eq_iff_eq_sub`, `neg_sub`).
  - *Commutative group with zero, on his word ("Add a commutative
    group-with-zero class and restate the eleven inverse lemmas"):*
    `CommGroupWithZero` in
    [Structures/Group.lean](Aim/Algebra/Structures/Group.lean) is a
    commutative monoid, a magma with zero, `x⁻¹` and `IsMulInvCancel`. A
    field is one, by an instance in
    [Theorems/Field.lean](Aim/Algebra/Theorems/Field.lean). Five lemmas ask
    `[CommGroupWithZero R]` and six ask it with
    `[Div R] [IsDivEqMulInv R]` beside. It is weaker than Mathlib's class
    of the same name: no `0⁻¹ = 0`, no `0 ≠ 1`, no division of its own.
    Notes Q649.
  - *Not done:* `AddCancelCommMonoid` keeps Mathlib's name; Bourbaki has
    no one word for it. `Arithmetic/Addition/Rules.lean` keeps three
    private helper lemmas on listed laws, for the tactics.
  - *Evidence:* `lake build` passes; 35 test and validation files pass,
    with the ladder checks in [tests/Algebra.lean](tests/Algebra.lean) and
    [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean). Notes Q644 to
    Q649.
- **The point:** an arithmetic lemma is stated for a list of law classes
  (`Theorems/Operation.lean`), for `[Field F]` or `[OrderedField F]` (389
  lemmas), or for the natural numbers, and no lemma is stated for a middle
  bundle. Working notes, Q367.
- **Design:** [laws, rungs and certificates](architecture/algebra-laws-rungs-certificates.md),
  with [a diagram](architecture/assets/algebra-ladder.svg).
  A law has a class and a short name that asks for that class only; a
  derived lemma asks for its rung; a number system proves the laws of its
  highest rung and has every derived lemma below it.
- **Decided 15 December 2026, by the user: the names are Mathlib's** ("For
  these it is important that the naming match mathlibs as close as
  possible. So lets go with mathlibs names"). Looked up in the pinned
  Mathlib that day: it has no ordered bundle (`OrderedCommRing`,
  `LinearOrderedField` and eleven more are absent), and writes an ordered
  structure as three binders. So the design's four ordered bundles are
  dropped. New classes: `CommRing`, `LinearOrder`, and the mixins
  `IsOrderedAddMonoid`, `IsOrderedCancelAddMonoid`, `IsStrictOrderedRing`.
  A lemma of an ordered abelian group asks
  `[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]`. Class fields
  take Mathlib's lemma names (`add_neg_cancel`, `neg_add_cancel`,
  `add_le_add_left`). That the ordered rungs follow Mathlib's spelling is
  Claude's reading of his words.
- **Scope:** the six steps of the design's "Order of work". It takes in
  ALG-001 gap 1 (a bundle that joins `+` and `≤`), ERRATA E-01 for
  multiplication, E-02 and E-04, and ALG-002.
- **Completion condition:** to be set when the design is agreed.
  Proposed: the rungs and their certificates are in `Structures/`; every
  lemma under `Aim/Algebra/Theorems/` is a law, a derivation or a derived
  lemma at one rung; the natural numbers have a certificate at their
  highest rung; `tests/` applies one derived lemma of each ordered rung to
  the natural numbers or to a structure that is not a field; `lake build`
  and `python scripts/check_conventions.py` pass.
- **Evidence for the design:** two scratch files compiled against the
  project on 15 December 2026 with no error, the second in Mathlib's
  spelling: the five new classes, a derivation of
  `le_of_add_le_add_left` from cancellation, seven certificates, two
  derived lemmas with proofs, and their use on the natural numbers,
  `LeanNat`, an ordered field and
  `[CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]`. The second file
  did not compile until a group was declared a cancellative monoid, which
  the project lacks. Not compiled: `IsStrictOrderedRing` for the natural
  numbers; removing the field's own `Sub`; the class-field renames.
- **Decided 15 December 2026, by the user: the folder.** He proposed
  "an Arithmetic/Addition etc.... where we would prove them all", and to
  the question of where and when answered "Yes": the derived lemmas go in
  `Aim/Algebra/Arithmetic/`, one folder for each operation, and a lemma
  moves there after its binders have changed. The arithmetic of
  `Theorems/Operation.lean` and `Theorems/Field.lean` goes with the 323
  of `Theorems/OrderedField/`. Working notes, Q370 and Q371.
- **Not decided:** whether `LinearOrder` stays beside `TotalOrder` (built
  that way, on Claude's recommendation) or replaces it; whether
  `OrderedField` stays as the contract and as the binder of the lemmas
  that divide (kept for now); the class names that match their own law
  but not Mathlib's: `IsAddLeftCancel`, `IsAddRightCancel`, and the
  inverse for `*` (`IsMulInvCancel`, `IsMulInv`, `IsInvMul`); who writes the binder
  changes on proved lemmas (step 4); the file names inside each
  operation's folder; the three theorems the natural numbers still need
  (`zero_le_one`, `zero_ne_one`, `mul_lt_mul_of_pos_left`).
- **The diagram** is generated by
  [scripts/render_algebra_ladder.py](scripts/render_algebra_ladder.py),
  which takes its layout from the sibling repository `appsec-review` and
  is run with that repository's Python.
- **Constraint:** the rule "prove before scaffolding". Steps 1 to 3 added
  definitions and one-line proofs and no hole. Step 5 adds three
  statements for the natural numbers.

## ALG-006 — The move library, anchored to the ladder

- **Tactic import:** [Aim.Algebra.Tactics](Aim/Algebra/Tactics.lean) loads
  both common tactic modules and the registered algebra rules.
  [Calculus](Aim/Analysis/Calculus/Calculus.lean) uses it. The Calculus
  module builds, and the plain-algebra examples and checks for `nth_rw`
  and `push_neg` pass with this import.
- **Expansion and cancellation:** `aim_algebra` exposes factors in
  distributed products before normalizing quotients. The borrowed square
  rule is registered for product normalization. The regression example in
  [PlainAlgebra.lean](tests/PlainAlgebra.lean) covers the monic quadratic
  identity after unfolding.
- **Status:** planned (the user, 15 December 2026: "Yes", to a draft of
  the list of moves with goal and hypothesis forms; and "I would like it
  to be anchored in proper algebra I can see and trace").
- **The point:** a move (add to both sides, cancel, move a term across)
  is one word in a proof; the tactic picks the left or right lemma. Each
  move names the lemmas it cites and the rung that carries it.
- **The draft:**
  [architecture/algebra-move-library.md](architecture/algebra-move-library.md).
  It is for his review. Nothing in it is decided and nothing under
  `Aim/` was changed for it.
- **Completion condition:** he has reviewed the draft and the points of
  its "Open" section are decided and recorded there (point 6 is; points
  1 to 5 are not); the work that
  follows from the decisions is entered here as steps, each with its own
  condition.
- **State today:** of 222 move lemmas looked up in Lean, 103 are proved,
  35 are proved and rest on an open proof, 64 are holes, 20 are not
  stated under that name. 24 rules of the tactics were private; 17 of
  them, and six public rules, carry a proof of a statement whose public
  lemma is an open exercise.
- **Step 2 of the draft done as far as it could go (15 December 2026),
  at the user's word** ("Yes, start step 2"). Five private rules that
  restate nothing are public: `add_neg_cancel_comm_assoc`,
  `mul_left_comm`, `mul_right_inj'`, `abs_abs` (Mathlib's names, looked
  up in the pinned Mathlib) and `ofNat_eq_numeral_add_one`. The private
  `ltRightIff` is retired for his `add_lt_add_iff_right`. 18 private
  rules remain. The 23 rules that restate his open exercises were left:
  removing one means proving his exercise or resting the tactic on a
  hole. **Decided by the user the same day: "Keep the copies".** A copy
  goes when he has proved its lemma and the lemma rests on nothing open. Evidence: `lake build` succeeds (276
  jobs), the 18 test files compile, `check_conventions.py` PASS (301
  files). Notes Q391, Q392.
- **The general level added to the draft (15 December 2026)**, after the
  user said "I thought there was a more generic structure to be done".
  The draft had left out the laws of an arbitrary operation (track A of
  SET-001, part written on 8 December 2026). It now has a section "The
  general level" that says what is written, what the design still lacks
  in Lean, and which moves could be proved once there. Whether to write
  the rest of the general laws is point 7 of "Open"; not decided. No Lean
  changed. Notes Q396.
- **The build list written (15 December 2026)**, at the user's word ("we
  should list exactly the indented list of what we want to build"; "I'm
  willing to pause here for the acceleration it will provide"). It is
  the section "The build list" of the draft: definitions of a function
  and of an operation, theorems proved once, bridges, one fact for each
  curried operation, the named lemmas, and one move that applies a
  function to both sides. Stage 1 is addition and the sign; stage 2 is
  multiplication. Tried in scratch and compiles. Nothing under `Aim/`
  is written. Waiting on him: whether the list is right, and who writes
  parts 1 to 4. Notes Q397.
- **The large step added to the draft (15 December 2026)**, at the
  user's word on the build list ("That is a lot of stuff. I was thinking
  like this": `add_expressions ≤ hab hcd`; "these would be like an
  orchestrator of those with some solver"). Section "The large step" of
  the draft: a class `Compatible op r s t`, one instance for each
  allowed case of `+` (his five proved lemmas), and the move
  `add_expressions` as a term and as a tactic that tidies with a small
  solver. Both of his examples compile in scratch. The build list stays
  as the fine level. Nothing under `Aim/` is written. Waiting on him:
  the names, and whether to build it now. Notes Q398.
- **The move log started (15 December 2026)**, at the user's word ("Lets
  try it on Subtraction. I will tell you the moves i would make and we
  record and dedupe"). Section "The move log: subtraction" of the draft:
  the 31 lemmas of `Subtraction/Subtraction.lean` in eight shapes, an
  empty log for his moves, an empty deduped table, and a suggested list
  of seven large moves to test against the log. Waiting on him: his
  moves, shape by shape. The question of building `add_expressions` now
  is left until the log is deduped. Notes Q399. The file's proofs,
  filled in by another session, were put back to `sorry` at his word
  (Notes Q400). Shape A logged (his `combine_cancel hamb b` and
  `move_right hba b`): both are the existing `add_both_sides` and
  `subtract_both_sides` under other names; one deduped move so far.
  Shape B logged the same day (his `add_both_sides (-c) at h`): the
  same move, so still one deduped move. He has proved five of the 31
  lemmas with it. Shape C logged the same day (his three steps for
  `sub_lt_sub_left`): the same move three times, with no negation
  lemma, so still one deduped move. Shape D logged the same day (his
  `multiply_inqequality_neg_one at hcd` and `add_inequalities hab hcd
  at hab` for `sub_lt_sub`): two more moves, neither built; three
  deduped moves and `fold_sub`. Shapes E to H to come. Notes Q401 to
  Q406, Q409. `sub_le_sub` is kept at his word as the model of a sign
  flip and an add ("Kept examples" in the draft; Notes Q412), and is
  the first test of the two moves of shape D when they are built.
- **`fold_sub` added (15 December 2026)** at the user's word: it writes
  every `x + -y` as `x - y`, in the goal or `at h`, by the one law
  `IsSubEqAddNeg.sub_eq_add_neg`. In
  [AimTactic.lean](Aim/Common/AimTactic.lean), with four examples in
  [tests/PlainAlgebra.lean](tests/PlainAlgebra.lean). Checked: `lake
  build` succeeds (276 jobs), all 18 files under `tests/` compile with
  no error, the conventions check passes. `help?` does not offer it.
  Notes Q408.
- **`#laws` added (15 December 2026)** at the user's word, after his
  question whether the algebra is enforced (Notes Q410): `#laws name`
  lists the law-class fields the proof of `name` rests on, through the
  project's lemmas and instances, and the open proofs under it. In
  [AimTactic.lean](Aim/Common/AimTactic.lean), with
  [tests/Laws.lean](tests/Laws.lean). Checked: `lake build` succeeds
  (276 jobs), all 19 files under `tests/` compile with no error, the
  conventions check passes (302 files). Notes Q411.
- **`exact_comm` added (15 December 2026)** at the user's word ("can we
  make the solver resolve commutative issues?"): `exact_comm h` closes
  the goal with `h` when the two differ only in the order and grouping
  of sums and products; it refuses where `+` does not commute. In
  [AimTactic.lean](Aim/Common/AimTactic.lean), with examples in
  [tests/PlainAlgebra.lean](tests/PlainAlgebra.lean). Checked:
  `AimTactic` and every module below the subtraction file build; the
  new examples pass in a scratch copy; the conventions check passes.
  The full build and four test files could not be checked at first,
  because his saved `Subtraction.lean` failed at two `exact` lines on
  term order. After he changed them to `exact_comm` and saved: `lake
  build` succeeds (276 jobs), all 19 files under `tests/` compile with
  no error, the conventions check passes (302 files). Notes Q416, Q417.
- **Multiplying by a signed fraction (16 December 2026)**, at the user's
  word ("we need a multiply (+/_)(p/q) for inequalities and or
  equations"): `aim_sign` proves `0 < c` or `c < 0` for a constant built
  from numerals with `-`, `/`, `⁻¹`; `aim_side_condition` uses it, so
  `multiply_both_sides`, `divide_both_sides`, `cancel_mul` and
  `cross_multiply` accept `1 / 2`, `-3 / 4`, `-2`;
  `multiply_both_sides (-1) at h` negates both sides and needs no `*`.
  The sign lemmas cited are his; `#laws` names those still open
  (`div_pos`, `neg_pos`, `neg_neg_of_pos`, `div_neg_of_neg_of_pos`,
  `neg_le_neg`, `lt_of_le_not_ge`). Notes Q420.
- **Zero tidy in `add_both_sides` (16 December 2026)**, at the user's
  word: the move cites `IsZeroAdd.zero_add` and `IsAddZero.add_zero`
  itself, so `0 + x` no longer survives in a file with no rules
  imported. New test file [tests/BareMoves.lean](tests/BareMoves.lean).
  Checked for both: `lake build` succeeds (278 jobs), all 20 files
  under `tests/` compile with no error, the conventions check passes
  (305 files). Notes Q421.
- **`contrapositive` moved to `AimTactic.lean` (16 December 2026)**, at
  the user's word ("move it to AimTactic"). It was written for the
  project on 3 December 2026 and sat in the file of Mathlib copies;
  [Tactics.lean](Aim/Common/Tactics.lean) now holds Mathlib copies
  only. Text moved unchanged; its name is now `Aim.contrapositive`.
  The formalization flashcards import
  [AimTactic.lean](Aim/Common/AimTactic.lean) as well (generator,
  deck README and `Examples.lean` regenerated). Checked: `lake build
  Aim.Common.Common Aim.Common.Tactics Aim.Common.AimTactic
  Aim.SetTheory.Theorems.Membership` succeeds; `tests/Tactics.lean`
  and the 72 flashcard examples compile with no error; the
  conventions check passes (305 files). **Not checked:** the full
  `lake build`, which stops at an error in the user's work in
  progress at `Subtraction/Negation.lean` line 326, and so the four
  test files that import it. Notes Q424, Q425.
- **`add_both_sides` cancels a subtracted term (16 December 2026)**,
  from the user's report on `neg_le_sub_iff_le_add`: in a file with no
  rules imported, adding `c` to `0 ≤ a - c + b` left
  `c ≤ a - c + b + c`. The move now cites
  `IsSubEqAddNeg.sub_eq_add_neg` and `neg_neg` itself before it
  cancels, so the result is `c ≤ a + b`. Tests added to
  [tests/BareMoves.lean](tests/BareMoves.lean). Checked on a
  throwaway copy of the project in which the one unfinished leg of
  `Negation.lean` was filled in: `lake build` succeeds (278 jobs), all
  20 test files and the flashcard examples compile with no error. In
  the checkout itself the full build still stops at that unfinished
  leg (line 435). Conventions check passes (305 files). Notes Q426.
- **`Subtraction/Negation.lean` proved by the user (16 December
  2026).** All 34 lemmas, no `sorry`. `#laws` on each: 6 to 14 laws,
  "No open proof under it" for every one. This also closes what was
  open under `sub_le_sub`, `sub_lt_sub_iff_left` and
  `multiply_both_sides (-1)`. Evidence: `lake build` succeeds in the
  checkout (278 jobs); all 20 test files and the flashcard examples
  compile with no error; conventions check passes (305 files);
  `proof_status.py --folder Algebra`: 350 of 642 with no hole. Still
  open: one `sorry` in `Subtraction.lean` (second leg of
  `lt_sub_iff_add_lt'`). Notes Q427. (Closed by him the same day:
  `Subtraction.lean` has no `sorry`. Notes Q428.)
- **Two facts into one (16 December 2026)**, at the user's word
  ("add_inequalities is perfectly fine, might as well do subtract, as
  well and both for equations"): `add_inequalities h₁ h₂ at h`,
  `subtract_inequalities h₁ h₂ at h`, `add_equations h₁ h₂ at h`,
  `subtract_equations h₁ h₂ at h` in
  [AimTactic.lean](Aim/Common/AimTactic.lean). The tidy of
  `add_both_sides` became the shared step `aim_tidy_sum`, which also
  cites `neg_add_rev` and `neg_zero`. Tests in
  [tests/TwoFacts.lean](tests/TwoFacts.lean). Checked: `lake build`
  succeeds (278 jobs), all 21 test files and the flashcard examples
  compile with no error, the conventions check passes (306 files).
  `#laws`: the `<` with `<` and `≤` with `<` cases rest on the open
  `lt_of_le_not_ge` (`OrderTheory/Orders/Preorder.lean`), through
  `add_lt_add` and `add_lt_add_of_le_of_lt`. Notes Q431.
- **Plain message where the type has no negation (16 December
  2026)**, at the user's word ("Yes, fix message"): in an
  `AddCancelCommMonoid`, `subtract_both_sides a at h` and
  `add_both_sides (-a) at h` said "Function expected at h". They now
  say that the type has no negation and name the cancelling lemmas.
  `add_both_sides` also says so when `h` is not a comparison or an
  equation. Tests in [tests/BareMoves.lean](tests/BareMoves.lean).
  Checked on a throwaway copy with the committed
  `AdditionSigns.lean`: `lake build` succeeds (278 jobs), all 21 test
  files and the flashcard examples compile with no error. In the
  checkout the full build stops at the user's proof in progress in
  `Addition/AdditionSigns.lean`. Conventions check passes. Notes Q435.
- **`cancel_add` where no rules are imported, and against a bare side
  (16 December 2026)**, from the user's report ("why doesn't the
  cancel tactics work"): it now cites the four cancelling lemmas of
  `Addition/Addition.lean` itself where the rule set is empty, and
  `at h` it reads a bare side as the term plus zero, so `a ≤ a + b`
  becomes `0 ≤ b`. It needs no negation. Tests in
  [tests/BareMoves.lean](tests/BareMoves.lean). Checked on a throwaway
  copy with the committed `AdditionSigns.lean`: `lake build` succeeds
  (278 jobs), all 21 test files and the flashcard examples compile
  with no error; conventions check passes (306 files). Notes Q436.
- **Open, the user's design point (16 December 2026):** the nouns
  should extend a two-sided law ("IsCancellable", and the same for the
  identity of `AddMonoid`) in place of the left and the right law
  listed separately. This revises the agreement of 3 December 2026
  ("the two-sided law is having both; it is not a third class"). Names
  and go-ahead asked; nothing written. Notes Q437.
- **`IsCancellable` written (16 December 2026)**, the class as the user
  wrote it, at his word ("Yes, put it in"): in
  [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean) it extends
  `IsAddLeftCancel` and `IsAddRightCancel` and has no field of its own;
  `AddCancelCommMonoid` in
  [Structures/Monoid.lean](Aim/Algebra/Structures/Monoid.lean) extends
  it. No instance and no lemma was changed. The agreement of 3 December
  is marked as revised in
  [natural-numbers.md](architecture/natural-numbers.md). Examples in
  [tests/Algebra.lean](tests/Algebra.lean). Checked on a throwaway copy
  with the committed `AdditionSigns.lean`: `lake build` succeeds (278
  jobs), all 21 test files and the flashcard examples compile with no
  error. The conventions check fails with 12 problems, all
  `set-variable-case` in
  `Aim/FormalConceptAnalysis/FormalConceptAnalysis.lean`, a file changed
  in the working tree and not by this work; none is in a file this
  work touched. Still open: the same form for the
  other pairs (identity in `AddMonoid` and `Monoid`, inverse, absorbing
  zero, distributivity) and their names. Notes Q438, Q439.
- **`IsAddIdentity` and `IsMulIdentity` written (16 December 2026)**,
  at the user's word ("IsAddIdentity and IsMulIdentity is fine"): each
  extends its left and right law and has no field of its own;
  `AddMonoid` and `Monoid` extend them. No instance and no lemma was
  changed. [Theorems/BinaryOperation.lean](Aim/Algebra/Theorems/BinaryOperation.lean)
  gains `isAddIdentity_iff` and `isMulIdentity_iff`: each class is the
  one general law `op.IsIdentity e`, said of `addition X` with `0` and
  of `multiplication X` with `1`. Examples in
  [tests/Algebra.lean](tests/Algebra.lean). Checked on a throwaway copy
  with the committed `AdditionSigns.lean`: `lake build` succeeds (278
  jobs), all 21 test files and the flashcard examples compile with no
  error; the conventions check passes (306 files; the 12 problems in
  `FormalConceptAnalysis.lean` are gone, by a change that is not this
  work's). Still open: the pairs for the inverse, the absorbing zero and
  distributivity. Notes Q440.
- **The remaining two-sided laws written (16 December 2026)**, at the
  user's word ("do the same for inverse, absorbing zero and
  distributivity"): `IsAddInverse`, `IsMulInverse`, `IsMulAbsorbing`,
  `IsDistrib` in [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean),
  each extending its left and right law with no field of its own.
  `AddGroup` and `Group` in
  [Structures/Group.lean](Aim/Algebra/Structures/Group.lean) extend the
  inverse ones; `CommSemiring` in
  [Structures/Semiring.lean](Aim/Algebra/Structures/Semiring.lean)
  extends `IsDistrib` and `IsMulAbsorbing`. `Field` keeps its one-sided
  list. No instance and no lemma was changed.
  [Theorems/BinaryOperation.lean](Aim/Algebra/Theorems/BinaryOperation.lean)
  gains `isMulAbsorbing_iff` and `isDistrib_iff`. So every left and
  right pair of the laws file now has its two-sided class. Checked on a
  throwaway copy with the committed `AdditionSigns.lean`: `lake build`
  succeeds (281 jobs), all 21 test files and the flashcard examples
  compile with no error; the conventions check passes (310 files).
  Notes Q441.
- **State of the ordered-field proofs, 16 December 2026 (his work):**
  `Addition/AdditionSigns.lean` has 34 of 36 proved; the two left are
  `add_lt_of_le_of_neg` and `add_lt_of_lt_of_neg`, the last two of the
  file. `Addition.lean`, `Negation.lean` and `Subtraction.lean` have no
  hole. `lake build` succeeds in the checkout (282 jobs). Open beneath
  them: six lemmas in
  [Orders/Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean), of which
  `lt_of_le_not_ge` lies under `add_lt_add` and
  `add_lt_add_of_le_of_lt`. Holes ahead: `Multiplication.lean` 6,
  `Signs.lean` 28, `Inverse.lean` 26, `Division.lean` 38, `Halves.lean`
  15, `AbsoluteValue.lean` 37; and below the order, `Operation.lean` 32
  and `Field.lean` 56. Algebra: 381 proved, 265 holes, 646 (59.0%).
  Notes Q449.
- **Later the same day (his work, commit `0cf16ce`):**
  `AdditionSigns.lean` 36 of 36, `Orders/Preorder.lean` 14 of 14 and
  `Multiplication/Multiplication.lean` 13 of 13. `lake build` succeeds
  (282 jobs). `#laws` on the 69 proved lemmas of `Addition.lean`,
  `AdditionSigns.lean`, `Multiplication.lean` and `Signs.lean`: no open
  proof under any. Next in his order: `Multiplication/Signs.lean`, 28
  holes. Notes Q450.
- **Later again (his work, commit `49b7e19`):** `Multiplication/Signs.lean`
  has no hole. Addition, subtraction, negation and multiplication of the
  ordered field are complete. `lake build` succeeds (282 jobs). Algebra:
  417 proved, 229 holes, 646 (64.6%). Holes left in the algebra, by
  file: `Field.lean` 56, `Operation.lean` 32, `Divisibility.lean` 14,
  `Division/Inverse.lean` 26, `Division/Division.lean` 38,
  `Division/Halves.lean` 15, `AbsoluteValue/AbsoluteValue.lean` 40
  (37 lemmas and the three propositions `abs_le`, `abs_lt`, `abs_mul`;
  the count 37 given before left those out),
  `CoordinateSpace/VectorOperations.lean` 8. These sum to 229, the
  number of "declaration uses `sorry`" warnings Lean gives for the
  folder. The breakdown by section is in notes Q456. Notes Q455.
- **Dependencies:** ALG-005 step 4 for the moves on `*` (the lemmas of
  `Multiplication/` still ask for an ordered field).
- **Context:** working notes,
  [Q389, Q390](Aim/Topology/Topology/NOTES.md); the earlier notes
  [algebra-moves-and-certificates.md](architecture/algebra-moves-and-certificates.md),
  Parts 2 to 2c, and
  [arithmetic-structure-ladder.md](architecture/arithmetic-structure-ladder.md),
  section 6.

## ALG-007 — The star format: basic lemmas of one operation, proved once

- **Status:** deferred (the user, 16 December 2026: "Lets fully design it
  and add it as a todo design for once we start sequences. Lets focus on
  getting proof debt complete").
- **Addition pilot (27 December 2026):** the layers are the user's, in
  his words in the [design](architecture/algebra-laws-rungs-certificates.md#addition-through-the-number-systems).
  [Operation properties](Aim/Algebra/Operations/Interface/Properties.lean)
  is the entry point for the laws of one operation, and no theorem file of
  `Operations/` or `Elements/` imports the classes of `+` and `*`.
  [Addition.lean](Aim/Algebra/Arithmetic/Addition/Addition.lean) defines
  `addition X`, [Addition properties](Aim/Algebra/Arithmetic/Addition/Properties.lean)
  relates the operation laws to `+`, and the
  [natural-number certificate](Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean)
  states the properties of `addition N`. Multiplication has the same two
  files under [Arithmetic/Multiplication](Aim/Algebra/Arithmetic/Multiplication/MultiplicationAggregator.lean).
  The 28 new bridge and certificate statements are learner exercises. The
  full star-format migration is deferred.
- **The magma (27 December 2026, his choice "Generic tuple"):**
  [additivePointedMagma X](Aim/Algebra/Arithmetic/Addition/PointedMagma.lean)
  is `(X, 0, addition X)` for any type with `0` and `+`, and
  `naturalAdditiveMonoid N` is that tuple at `N`. Multiplication has
  [multiplicativePointedMagma X](Aim/Algebra/Arithmetic/Multiplication/PointedMagma.lean).
  Definitions only; no theorem about the generic tuples is stated. Checks in
  [tests/NaturalNumbers.lean](tests/NaturalNumbers.lean).
- **Open from the pilot:** the [sketch](architecture/sketches/Star.lean)
  no longer compiles, because the library now has four of its names.
- **The point:** a basic lemma of one operation is proved once, for any
  operation `op`, written `a ⋆ b`; addition and multiplication are two
  cases, each one line. His words: "I'd love to just have the theorems in
  generic "star" format and then have that for mult and addition", and of
  the scope: "I would "star" the fundamental lemmas in + and *. It would
  be easy to run away with it."
- **The design:**
  [architecture/star-format.md](architecture/star-format.md). The code
  compiles as a sketch,
  [architecture/sketches/Star.lean](architecture/sketches/Star.lean):
  6 general laws and 2 bundles, 19 star lemmas, 8 theorems that tie the
  classes and the nouns to them, 32 cases under Mathlib's names.
- **Decided by him, 16 December 2026:** the scope is the basic lemmas
  (semigroup, monoid, group); the symbol is `a ⋆ b`; the star lemmas take
  `{X : Type u} {op : BinaryOperation X}` from one `variable` line, an
  exception to the binder rule for those two names.
- **Files it will touch:**
  [Laws/Operation.lean](Aim/Algebra/Laws/Operation.lean),
  [Theorems/BinaryOperation.lean](Aim/Algebra/Theorems/BinaryOperation.lean),
  [Theorems/Group.lean](Aim/Algebra/Theorems/Group.lean),
  [conventions.json](Aim/Common/conventions.json), and a new
  `tests/Star.lean`.
- **Completion condition:** steps 1 to 5 of the design's order of work
  are under `Aim/` (the laws and bundles, the nineteen star lemmas with
  no `sorry`, the eight theorems, the cases with new names, the
  convention and the tests); `lake build` succeeds, `tests/Star.lean`
  compiles and `python scripts/check_conventions.py` passes; and each
  point of the design's "Open" section is decided and recorded there.
- **Revisit trigger:** work on sequences starts.
- **Bears on proof debt, and does not reduce it:** ten statements that
  are holes today are one-line cases of a star lemma (eight for `+` in
  [Theorems/Operation.lean](Aim/Algebra/Theorems/Operation.lean), two for
  `*` in [Theorems/Field.lean](Aim/Algebra/Theorems/Field.lean); each
  checked in a throwaway file on 16 December 2026). They stay holes for
  him unless he says otherwise; it is point 1 of the design's "Open".
- **Dependencies:** none. It adds names and changes no existing lemma.
- **Checked on 16 December 2026:**
  `lake env lean architecture/sketches/Star.lean`, no error, no warning,
  no `sorry`. Notes Q445 to Q448.
- **Names now taken (26 December 2026).** The [sketch](architecture/sketches/Star.lean)
  uses `op.IsCancellable` and `op.IsInverse` for a whole operation. In
  [Aim/Algebra/Elements](Aim/Algebra/Elements/ElementsAggregator.lean) they are
  about one element. The [design](architecture/relations-functions-maps.md#laws-of-one-operation)
  calls the whole-operation laws `op.Cancellative` and `op.IsInverseOperation`.

## ALG-008 — Reorganize the arithmetic lemmas by operation

- **Status:** active. The addition pilot is in
  [Arithmetic/Addition](Aim/Algebra/Arithmetic/Addition/AdditionAggregator.lean),
  with the definition of `addition X`, its properties, basic identities,
  cancellation, order, signs, and tactic registrations.
  [Arithmetic/Multiplication](Aim/Algebra/Arithmetic/Multiplication/MultiplicationAggregator.lean)
  has the definition of `multiplication X` and its properties.
  The [proof worklist](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md) points
  to the new files. The natural-number addition and monoid certificates are
  described in [NAT-001](#nat-001--peano-systems-iteration-and-arithmetic-on-the-natural-numbers).
  For the addition pilot, `lake build` (398 jobs), all 28 Lean test files
  and the 7 files under `validation/lean/`, the conventions check, and the
  ordered-field flashcard validator pass (27 December 2026).
  In `Addition/`, negation is assumed only by the two derivations of
  cancellation in `Cancellation.lean` and by the tactic registrations of
  `Rules.lean`.
- **The other four folders (27 December 2026).**
  [Subtraction/](Aim/Algebra/Arithmetic/Subtraction/SubtractionAggregator.lean),
  [Multiplication/](Aim/Algebra/Arithmetic/Multiplication/MultiplicationAggregator.lean),
  [Division/](Aim/Algebra/Arithmetic/Division/DivisionAggregator.lean) and
  [AbsoluteValue/](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValueAggregator.lean)
  now hold the files that were under `Theorems/OrderedField/`, whole and
  unedited. In each folder the file named after its folder became
  `Order.lean`. `Theorems/Operation.lean` is gone: its 73 statements are
  split by operation into `Subtraction/Basic.lean` (49),
  `Multiplication/Basic.lean` (10) and `Division/Basic.lean` (14), with
  every proof and open exercise as it was. Imports, aggregators, the
  [proof worklist](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md), the
  flashcard sources and the documents point to the new files. Four private
  copies of proved lemmas were removed from the two `Rules.lean` files and
  the tactics now cite the named lemmas. Checked: `lake build` (401 jobs),
  35 test and validation files, the conventions check, the notation check,
  the flashcard validator, and `lake build` in `validation/mathlib` (513
  jobs). Open proofs under `Aim/Algebra`: 334 before and after.
- **The field and the duplicates (27 December 2026, later the same day,
  on the user's instruction).**
  1. `Field` extends `CommRing` and `CommGroupWithZero` and lists no law
     ([Structures/Field.lean](Aim/Algebra/Structures/Field.lean)).
     `CommGroupWithZero` asks for `0 ≠ 1` and defines `a / b`.
     `OrderedField` extends `Field` and `LinearOrder`. A type with the ten
     textbook laws is still certified by `instance : Field Q := { }`:
     `mul_zero_of_mul_add` and `zero_mul_of_mul_comm` are the field's old
     proofs of `mul_zero` and `zero_mul`, each followed by its instance.
  2. `Theorems/Field.lean` is gone. Its 66 statements are restated and
     moved: the 2 derivations and 4 lemmas to
     [Multiplication/Basic.lean](Aim/Algebra/Arithmetic/Multiplication/Basic.lean),
     11 to [Multiplication/Ring.lean](Aim/Algebra/Arithmetic/Multiplication/Ring.lean)
     for `[CommRing R]`, 7 to
     [Multiplication/ZeroDivisors.lean](Aim/Algebra/Arithmetic/Multiplication/ZeroDivisors.lean),
     31 to [Division/Basic.lean](Aim/Algebra/Arithmetic/Division/Basic.lean)
     for `[CommGroupWithZero R]`, 10 to
     [Division/Field.lean](Aim/Algebra/Arithmetic/Division/Field.lean) for
     `[Field F]`, and `sub_eq_add_neg` to `Subtraction/Basic.lean`. The ten
     proved ones compile unchanged. Open proofs stay open.
  3. The 20 duplicates: each proved copy under a project name is removed
     and its proof is under Mathlib's name (5 in `Addition/` and
     `Subtraction/`, 3 in `Division/Basic.lean`, 12 in
     `Division/Order.lean`). The tactics cite Mathlib's names.
  4. `abs` is defined for a group with a linear order
     ([AbsoluteValue/AbsoluteValue.lean](Aim/Algebra/Arithmetic/AbsoluteValue/AbsoluteValue.lean)).
     Of its 55 lemmas, 45 ask for the ordered abelian group (all 15 proved
     ones among them), 7 open ones for the strictly ordered commutative
     ring, and 3 for the ordered field
     ([AbsoluteValue/Basic.lean](Aim/Algebra/Arithmetic/AbsoluteValue/Basic.lean)).
  Checked: `lake build` (404 jobs), 35 test and validation files, the
  conventions check (437 files), the notation check, the flashcard
  validator, `lake build` in `validation/mathlib` (513 jobs). Open proofs
  under `Aim/Algebra`: 334 before, 314 after; the 20 fewer are the 20
  proofs that moved.
- **Still to do.**
  1. **Open exercise:** `mul_pos_of_mul_lt_mul_of_pos_left` in
     [Theorems/Ordered.lean](Aim/Algebra/Theorems/Ordered.lean),
     `0 < a → 0 < b → 0 < a * b` in a strictly ordered commutative
     semiring. Stated with `sorry` on the user's instruction of 27 December
     2026 ("If we are adding new lemmas. Sorry them they will be good
     practice"). It is followed by the instance of `IsMulPos`. The 62 proved
     lemmas of multiplication and order (`Multiplication/Order.lean`,
     `Signs.lean`, `Rules.lean`, `NumeralRules.lean`) now ask for
     `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`, with no proof
     edited, and rest on it: `#print axioms` on any of them, and on what
     cites them, shows `sorryAx` until it is proved.
     `OrderedField` extends `Field`, `LinearOrder` and
     `IsStrictOrderedRing`; `Theorems/OrderedField/Satisfies/` is removed,
     because its two certificates are parents of the class now. A textbook's
     two order laws certify an ordered field through
     [Theorems/OrderedRing.lean](Aim/Algebra/Theorems/OrderedRing.lean)
     (27 December 2026, on the user's "Copy them over"):
     `zero_le_one_of_mul_pos` and `mul_lt_mul_of_pos_left_of_mul_pos` are
     copies of his proofs of `zero_le_one` and `mul_lt_mul_of_pos_left`,
     followed by the instance of `IsStrictOrderedRing`. The five lemmas the
     first copy cites (`mul_lt_mul_of_pos_right`, `mul_lt_mul_of_neg_right`,
     `mul_pos_of_neg_of_neg`, `mul_self_pos`, `mul_self_nonneg`) ask for
     `[CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [IsMulPos R]`,
     proofs unchanged. `tests/Algebra.lean` certifies an ordered field from
     `IsAddLEAddLeft` and `IsMulPos` with `{ }`, and the two derivations
     rest on no open exercise.
  2. The lemmas of division and order (`Division/Inverse.lean`,
     `Order.lean`, `Halves.lean`) ask for `[OrderedField F]`. That is their
     structure; no change is planned.
  3. `Theorems/OrderedField/` still holds `Order/`, the aggregator and the
     worklist.
- **Scope:** Carry out the folder move agreed in
  [ALG-005](#alg-005--arithmetic-lemmas-filed-by-law-and-by-rung) one
  operation at a time. Group the derived arithmetic lemmas that were spread
  across `Theorems/Operation.lean`, `Theorems/Field.lean` and
  [OrderedField/](Aim/Algebra/Theorems/OrderedField/) under
  `Aim/Algebra/Arithmetic/` as their hypotheses are updated. Follow the
  [existing order of work](architecture/algebra-laws-rungs-certificates.md#order-of-work).
- **Completion condition:** Each operation has its derived lemmas in
  dependency order in one folder. Imports, aggregators and the
  [proof worklist](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md)
  point to the new locations. Existing proofs and open exercises are
  preserved, and `lake build` and `python scripts/check_conventions.py` pass.

## ALG-009 — Complete the outstanding Algebra theorem proofs

- **Status:** planned (25 December 2026).
- **Scope:** Complete the learner proofs open in
  [Algebra/Theorems/](Aim/Algebra/Theorems/) at `0bbc5f1`, including
  any moved by [ALG-008](#alg-008--reorganize-the-arithmetic-lemmas-by-operation).
  Of 576 declarations, 354 had proofs and 222 were open. Of those open,
  159 came from the [15 December arithmetic expansion](Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md#added-15-december-2026-the-rest-of-mathlibs-arithmetic).
  Track individual exercises in Lean.
- **Completion condition:** All 222 statements have proofs in their
  current locations. Verify with `python scripts/proof_status.py --folder Algebra --files`
  and a successful `lake build`.

## ALG-010 — Declare algebraic structures as tuples

- **[Review outline](architecture/algebra-redesign-outline.txt)** groups the
  mathematical dependencies, existing Lean declarations, learner exercises
  and open tuple decisions in plain text.
- **Running [redesign notes](architecture/algebra-redesign-notes.md)** cover
  tuple data, translations, cancellation and maps preserving the operations.
  The natural number examples connect the two operations by distributivity.
- **Status:** done for the whole-type natural addition and multiplication
  tuples, `(N, 0, +)` and `(N, 1, ·)`.
  [PointedMagmaData](Aim/Algebra/Structures/PointedMagmaData.lean) stores the
  carrier, distinguished element and law. The mapping on pairs is computed from
  the law. Until 26 December 2026 it was named `MonoidData`. `M.IsUnital`,
  `M.IsMonoid` and `M.IsCommutative` are certificates on the one structure.
- **Operations (26 December 2026).** [Aim/Algebra/Operations](Aim/Algebra/Operations/OperationsAggregator.lean)
  has Bourbaki's law of composition, opposite, induced and quotient laws,
  translations and laws of action. A law on a specified
  subset is `LawOfComposition {x // x ∈ A}`, with mapping `op.toMappingOn`.
  The definitions compile and the theorem proofs are learner exercises.
  Homomorphisms and products of laws are not written.
- **Elements (26 December 2026).** [Aim/Algebra/Elements](Aim/Algebra/Elements/ElementsAggregator.lean)
  has the identity, absorbing, idempotent, cancellable and invertible elements
  of one operation. Those of two operations are
  [ALG-011](#alg-011--special-elements-of-two-operations).
- **Current scope (26 December 2026, the user's word).** The additive and
  multiplicative structures on the natural numbers, and only what building
  the natural numbers needs, stopping before `Ring`.
- **Multiplication (26 December 2026).** His words: "stop before semi ring but
  bring multiplication up to the same status as addition", and then "do not
  prove theorems". [CommMonoid.lean](Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean)
  has the certificate and the tuple `naturalMultiplicativeMonoid N`.
  [NaturalNumberMultiplication.lean](Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberMultiplication.lean)
  states the general laws. Cancellation of a nonzero factor is stated in
  [Multiplication.lean](Aim/NumberSystems/NaturalNumbers/Theorems/Multiplication.lean).
  All thirteen new theorems are learner exercises. The semiring tuple
  `(N, 0, 1, +, ·)` is not written. Multiplication and the order (Landau,
  Theorems 32 to 36) still wait for the theorems about `<`, as recorded in
  NAT-001.
- **Order of the proofs (26 December 2026).** [The proof path](architecture/proof-path-relations-to-monoid.md)
  numbers 116 open theorems from relations to `(N, 1, ·)` in the order to prove
  them, and lists the other 234 as extra practice.
- **Direction:** Follow [Bourbaki](Aim/Algebra/READINGS.MD#abstract-algebra-and-algebraic-structures)
  for the order of development. Use universal algebra to describe operations
  by arity, [model theory](architecture/logic-foundations.md) to distinguish
  the data from the laws they satisfy, and category theory to ask what
  mappings preserve. These are design guides for the algebra.
- **Changed 27 December 2026.** `(N, 0, +)` is now
  `additivePointedMagma N`, which is `PointedMagmaData.ofTuple ⟨N, 0, addition N⟩`;
  see [ALG-007](#alg-007--the-star-format-basic-lemmas-of-one-operation-proved-once).
  It equals the declaration below by definition.
- **Agreed declaration.** Use `PointedMagmaData.ofTuple ⟨N, 0, (· + ·)⟩` for
  `(N, 0, +)`, following the [metric pairs](Aim/MetricSpaces/Spaces/MetricCoordinateSpaces.lean).
  The [constructor and conversion conventions](architecture/algebra-redesign-notes.md#agreed-declaration-style)
  are implemented for this tuple.
  [NaturalNumberAddition](Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean)
  also carries the Peano system and the recursion equations. Its
  [additive certificate](Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
  supplies the monoid laws.
- **Evidence:** the [natural addition declaration](Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
  builds. Its zero, curried operation, evaluation on pairs and tuple
  agree by definitional equality. The transfer of the monoid certificate
  remains a learner exercise. See the [checks](validation/lean/FunctionConversions.lean).
- **Completion condition:** A tuple declaration for natural number addition
  compiles and its distinguished element and operation agree with the
  existing zero and addition. The design explains how the tuple uses the
  [underlying set](Aim/Algebra/Structures/BareSet.lean) and how to access
  its law certificates.

## ALG-011 — Special elements of two operations

- **Status:** deferred (26 December 2026, at the user's word).
- **Revisit trigger:** work on `Ring` starts. The current work builds the
  additive and multiplicative structures on the natural numbers and stops
  before rings; see [ALG-010](#alg-010--declare-algebraic-structures-as-tuples).
- **Scope:** zero divisors, nilpotent elements, irreducible elements and prime
  elements, added to [Aim/Algebra/Elements](Aim/Algebra/Elements/ElementsAggregator.lean).
  Zero divisors and nilpotent elements come first. Irreducible and prime
  elements need [divisibility](Aim/Algebra/Divisibility.lean) and integral
  domains.
- **Source:** Bourbaki, *Algebra I*, I, §8, no. 1, p. 98, for divisors of zero
  and nilpotent elements. There the divisors of zero are the elements that are
  not cancellable, and in a nonzero ring 0 is one of them. No source has been
  chosen for irreducible and prime elements.
- **Completion condition:** the four notions are defined and exported by
  `ElementsAggregator.lean`, a theorem states that the divisors of zero of a
  ring are the elements that are not cancellable under multiplication, and
  the definitions are checked on examples in [tests/Elements.lean](tests/Elements.lean).

## ALG-012 — An ordered field by `<`, by `≤` and by its positive elements

- **Status:** done for the classes and the certificates (27 December 2026,
  on the user's choice "Set up three": "Structures by <, by ≤ and by P; each
  certificate stated, new proofs left sorry"). The proofs are learner
  exercises.
- **Why.** The user, the same day: "The difference is really the tuple
  (X, *, *, 0, 1, (< or <=))". Each book adds one primitive to the field:
  Rudin `<`, Bourbaki `≤`, Lang and Olmsted a set `P`. The survey is in
  Notes Q655 to Q657.
- **Result.**
  [OrderedFieldPresentations.lean](Aim/Algebra/Structures/OrderedFieldPresentations.lean)
  has `OrderedFieldLT`, `OrderedFieldLE` and `OrderedFieldCone`, and the
  relations `LEOfLT` and `LTOfLE`. Four law classes are new: `IsLTTrans`
  and `IsLTTrichotomy` in
  [OrderRelations.lean](Aim/OrderTheory/OrderRelations.lean),
  `IsAddLTAddLeft` and `IsMulNonneg` (Bourbaki's (OR)) in
  [Laws/Ordered.lean](Aim/Algebra/Laws/Ordered.lean). Each class has an
  instance of `OrderedField`:
  - by `<`: [Theorems/OrderedFieldLT.lean](Aim/Algebra/Theorems/OrderedFieldLT.lean),
    seven statements, all open;
  - by `≤`: [Theorems/OrderedFieldLE.lean](Aim/Algebra/Theorems/OrderedFieldLE.lean),
    three statements, all open; `ltOfLE_mul_pos` is where the law with `≤`
    becomes the law with `<`;
  - by `P`: part 5 of [Theorems/PositiveCone.lean](Aim/Algebra/Theorems/PositiveCone.lean),
    assembled from the lemmas already proved there; it rests on no open
    exercise.
  `OrderedField` is unchanged. [tests/Algebra.lean](tests/Algebra.lean)
  certifies an abstract type from each presentation.
- **Not done.**
  1. The other direction: that an `OrderedField` has each presentation.
     For the cone it is the theorem `isPositiveCone_positiveCone`.
  2. That the order of a cone gives the cone back.
  3. Bourbaki's ordered ring, with an order that need not be total and a
     ring that may have zero divisors. It waits for the integral domain.
- **Completion condition:** the three classes compile, each has a compiled
  instance of `OrderedField`, and a test certifies an abstract type from
  each. Met on 27 December 2026.

## GRAY-001 — Four exercises from Jeremy Gray

- **Status:** active. An occasional reading sequence alongside the study
  of algebraic structures. The proofs are reserved for the learner.
- **Further reading:** [Cohn and Pollard](Aim/Algebra/READINGS.MD#further-reading).
- **Scope:** the [algebra guide](Aim/Algebra/READINGS.MD) starts with
  Lemma 1.1 (products of sums of two squares). The
  [number theory guide](Aim/NumberTheory/READINGS.MD) continues with
  Lemma 1.2 (quotients), Lagrange’s switching theorem and Lemma 3.1
  (a discriminant square modulo an odd integer).
- **Progress:** [Lemma 1.1](Aim/Algebra/Theorems/Identities/SumsOfSquares.lean)
  is an open Lean exercise. The other three are recorded with their
  hypotheses and page references. Check the prime-divisor assumption
  and proper representation against Gray’s proofs before formalizing.
- **Completion condition:** all four exercises have been worked through
  by the learner, with any changes to Gray’s hypotheses recorded in the
  guides. Check any Lean proofs with the relevant build.

## RAT-001 — The rational numbers as a declared contract

- **Status:** deferred (direction given by the user on 4 December 2026).
- **Scope:** do for the rational numbers what was done for the real
  numbers: declare a contract and prove against it, and construct the
  rational numbers later. The user's words for the contract: an ordered,
  Archimedean field.
- **Completion condition:** to be set with the design. The first step is
  to settle what the contract says.
- **Revisit trigger:** the user says the proof side has caught up, and
  steps 1 to 4 of the order of work in NAT-001 are proved.
- **Open in it.** "Ordered Archimedean field" does not single out the
  rational numbers: the real numbers are one too, and so is every field
  between them. Two ways to say what is special. Recommended: an ordered
  field in which every element is a quotient of a difference of two casts
  of natural numbers by a nonzero cast; the Archimedean property is then
  a theorem. Or no separate type: the rational elements of any ordered
  field as a set, which is enough to state density in the real numbers.
  Not settled.
- **Dependencies:** `OrderedField` in
  [Structures/Field.lean](Aim/Algebra/Structures/Field.lean), whose
  lemmas are partly open; `natCast` in
  [Archimedean.lean](Aim/Algebra/Archimedean.lean), which rests on the
  open theorem `recursion`.

## GEO-001 — Parabolas

- **Status:** done (29 December 2026).
- **Scope:** define parabolas as sets of points in the coordinate plane.
- **Completion condition:** the definition and membership statement are
  exported by [AnalyticGeometry](Aim/Geometry/AnalyticGeometry/AnalyticGeometryAggregator.lean)
  and build. Learner proofs may remain open.
- **Evidence:** [Parabola.lean](Aim/Geometry/AnalyticGeometry/ConicSections/Parabola.lean) defines `parabola`, the
  points equidistant from a focus and a directrix, with `mem_parabola_iff`,
  and the standard equations `verticalParabola` (`x² = 4 p y`) and
  `horizontalParabola` (`y² = 4 p x`). The distance from a point to a line,
  `pointLineDistance`, was added to
  [LineDistances.lean](Aim/Geometry/AnalyticGeometry/Lines/LineDistances.lean) for
  it. The graph interface now includes `focusDirectrixGraph` for any
  orientation, the vertical function when `4 * p ≠ 0`, and the inverse
  graph with its two horizontal branches. Their agreement with the metric
  definition and the projection formulas are exercises. See GEO-005.

## GEO-002 — Hyperbolas

- **Status:** done (29 December 2026).
- **Scope:** define hyperbolas as sets of points in the coordinate plane.
- **Completion condition:** the definition and membership statement are
  exported by [AnalyticGeometry](Aim/Geometry/AnalyticGeometry/AnalyticGeometryAggregator.lean)
  and build. Learner proofs may remain open.
- **Evidence:** [Hyperbola.lean](Aim/Geometry/AnalyticGeometry/ConicSections/Hyperbola.lean) defines `hyperbola`,
  the points whose distances from two foci differ by `2 a`, with
  `mem_hyperbola_iff`, and the standard equations `horizontalHyperbola`
  (`x² / a² - y² / b² = 1`) and `verticalHyperbola` (`y² / a² - x² / b² = 1`).
  `lake build` passes; all 11 statements of the file are open. Asymptotes
  are not stated. See GEO-005.

## GEO-003 — Circles

- **Status:** done (29 December 2026).
- **Scope:** define circles in the coordinate plane using a center and radius.
- **Completion condition:** the definition and membership statement are
  exported by [AnalyticGeometry](Aim/Geometry/AnalyticGeometry/AnalyticGeometryAggregator.lean)
  and build. Learner proofs may remain open.
- **Evidence:** [Circle.lean](Aim/Geometry/AnalyticGeometry/ConicSections/Circle.lean) defines `circle c r`, the
  points at distance `r` from `c`, with `mem_circle_iff`, the standard
  equation `standardCircle h k r` and the general form `generalCircle d e f`.
  `circleGraph` gives the full relation. The functions `upperSemicircle`
  and `lowerSemicircle` use the horizontal diameter as their domain.
  The graph, range and metric equivalences are exercises. See GEO-005.
- **Unit circle:** `unitCircle F` specializes `circleGraph 0 0 1` to ordered
  pairs. The exercise `mem_unitCircle_iff` gives the equation `x² + y² = 1`.

## GEO-004 — Planes and hyperplanes

- **Status:** planned.
- **Scope:** define planes in three dimensions and hyperplanes in finite
  dimensions using the project's [coordinate spaces](Aim/Algebra/CoordinateSpace/CoordinateSpace.lean).
- **Completion condition:** [AnalyticGeometry](Aim/Geometry/AnalyticGeometry/AnalyticGeometryAggregator.lean)
  exports both definitions and their membership statements, and builds.
  The definitions agree in dimension three. Learner proofs may remain open.
- **Folder prepared (29 December 2026, at the user's word: "add a Planes
  with boilerplate to accumulate files in later"):**
  [Planes/](Aim/Geometry/AnalyticGeometry/Planes/PlanesAggregator.lean) holds
  one placeholder file,
  [Planes.lean](Aim/Geometry/AnalyticGeometry/Planes/Planes.lean), with no
  declarations, and is exported by AnalyticGeometry. The same day the line
  files moved to
  [Lines/](Aim/Geometry/AnalyticGeometry/Lines/LinesAggregator.lean):
  `StraightLines.lean` and `LineDistances.lean`. `Translations.lean` stays
  directly under `AnalyticGeometry/`, since it moves any set of points.
  `lake build` (420 jobs) and the conventions check (453 files) pass. The
  item itself is not started.

## GEO-005 — The conic sections folder, ellipses, and the general second-degree equation

- **Status:** done (29 December 2026).
- **Requested by the user (29 December 2026):** "We need to include the
  AnalyticGeometry/ConicSections/ containing ConicSections.lean (contains
  common things like discriminant) Circle.lean, Parabola.lean, Ellipse.lean,
  Hyperbola.lean each should contain it's def ie for circle 'Set of all
  points equidistant' etc... as well as their standard equation. We may want
  to consider the equationas as well with the coordinates swapped. Algebra
  (somewhere in there should have the General Second Degree equation
  Ax^2 ...".
- **Scope:** the folder [ConicSections](Aim/Geometry/AnalyticGeometry/ConicSections/ConicSectionsAggregator.lean)
  with the shared file and one file for each curve, and the second-degree
  expression in Algebra. GEO-001, GEO-002 and GEO-003 are the parabola, the
  hyperbola and the circle.
- **Completion condition:** each curve has its definition by distances, its
  standard equation, a statement that the two agree, and a statement for the
  coordinates swapped; the general second-degree equation and its
  discriminant are defined; the folder is exported by
  [AnalyticGeometry](Aim/Geometry/AnalyticGeometry/AnalyticGeometryAggregator.lean)
  and builds. Learner proofs may remain open.
- **Evidence:**
  - [SecondDegreeEquation.lean](Aim/Algebra/SecondDegreeEquation.lean):
    `secondDegree a b c d e f x y` uses only one, addition and multiplication, exported by
    [AlgebraAggregator](Aim/Algebra/AlgebraAggregator.lean).
  - [ConicSections.lean](Aim/Geometry/AnalyticGeometry/ConicSections/ConicSections.lean): `generalConic`,
    `conicDiscriminant` (`b² - 4ac`), the three types `IsEllipticType`,
    `IsParabolicType` and `IsHyperbolicType`, and `swapCoordinates`.
  - [ConicGraphs.lean](Aim/Geometry/AnalyticGeometry/ConicSections/ConicGraphs.lean)
    supplies `generalConicGraph`, the inverse graph interpretation of
    coordinate swapping and the two halves of a graph cut by a horizontal
    line. GEO-001 and GEO-003 use `Function.ofGraph` on these halves.
    [SquareRoot.lean](Aim/Borrowed/SquareRoot.lean) isolates
    `HasNonnegSquareRoots` so the branch functions need no completeness
    assumption. Complete ordered fields use the existing borrowed theorem.
  - [Ellipse.lean](Aim/Geometry/AnalyticGeometry/ConicSections/Ellipse.lean): `ellipse f₁ f₂ a`, the points whose
    distances from two foci have the sum `2 a`, and `standardEllipse a b`
    (`x² / a² + y² / b² = 1`). The equation with the coordinates swapped is
    `standardEllipse b a`.
  - Each curve file states that the definition by distances is the standard
    equation, what swapping the coordinates gives, the equation as a
    `generalConic`, and its type by the discriminant.
  - Corrected the quadratic coefficients in
    [verticalHyperbola_eq_generalConic](Aim/Geometry/AnalyticGeometry/ConicSections/Hyperbola.lean).
    For `y² / a² - x² / b² = 1`, the coefficients of `x²` and `y²` are
    `-a²` and `b²`. The proof remains an exercise.
  - At the original build, `lake build` (417 jobs) and `python scripts/check_conventions.py`
    (450 files) passed. The new files then held 51 open statements (47 when written, four more with the predicates below). Five more were
    added to [StraightLines.lean](Aim/Geometry/AnalyticGeometry/Lines/StraightLines.lean)
    (`isStraightLine_horizontalLine`) and
    [LineDistances.lean](Aim/Geometry/AnalyticGeometry/Lines/LineDistances.lean)
    (`pointLineDistance` and four statements about it). No proof was written.
- **Original choices made by Claude:** the definitions by
  distances are over a complete ordered field. The circle and parabola
  equations now require only the operations they use. The standard parabola,
  ellipse and hyperbola have the vertex or center at the origin, and a
  shifted one is a `translateBy`; squares are written `x ^ 2` with the
  borrowed power; the names.
- **Proof arguments removed (29 December 2026, at the user's word: "Let's
  fix these first: 15 definitions carry a proof argument they never use").**
  As first written, the side conditions were proof arguments of the
  definitions, after `twoPointLine`. A proof argument about `b` stops
  `rw [b_eq]` from replacing `b` ("motive is not type correct"; notes Q666).
  They are removed from the nine conic definitions and from `generalLine`,
  `twoPointLine`, `interceptLine`, `parametricLine`, `slope` and
  `perpendicularBisector` in
  [Lines/](Aim/Geometry/AnalyticGeometry/Lines/LinesAggregator.lean). A side
  condition is now a hypothesis of each theorem that needs it. `IsStraightLine`
  and `ArePerpendicularLines` state theirs with `∧`. Four predicates hold the
  conditions of the curves, after `IsStraightLine`: `IsCircle`, `IsParabola`,
  `IsEllipse` and `IsHyperbola`, each with one open statement that the
  standard equation is such a curve. `lineDistance`, `pointLineDistance` and
  `parabola` keep the proof they use. `lake build` (420 jobs) and the
  conventions check (453 files) pass; the one proved theorem,
  `mem_generalLine_iff`, kept its proof. Notes Q669.
- **Not included:** asymptotes, eccentricity, the focus and directrix form
  of the ellipse and hyperbola, rotation of axes, the classification of
  `generalConic` by its discriminant as a theorem, and the degenerate cases.

## GEO-006 — Hilbert's plane incidence properties

- **Status:** done (statements only).
- **Scope:** use ordered pairs and `Graph.IsLine` in the coordinate plane over a field.
- **Completion condition:** Geometry exports exercises on the unique line through
  two distinct points, two distinct points on each line, and three noncollinear
  points. No new axioms are assumed.
- **Evidence:** [PlaneIncidence.lean](Aim/Geometry/Hilbert/PlaneIncidence.lean)
  builds through `Aim.Geometry.GeometryAggregator`. All three proofs remain open.

## GEO-007 — Revisit field hypotheses for lines and secants over the integers

- **Status:** deferred.
- **Revisit trigger:** once the [integer construction](#rel-003--equal-sums-and-the-construction-of-the-integers)
  supplies a ring instance. Use the [ring hierarchy](Aim/Algebra/Structures/Ring.lean)
  available then, including `CommRing` if that is the integer interface.
- **Scope:** review the seven statements currently using `Field` in the
  Cartesian plane. Keep the existing `Graph` and `Function` interfaces.
  - [LineGraphs.lean](Aim/Geometry/AnalyticGeometry/Lines/LineGraphs.lean)
    covers `range_lineFunction_zero` and `range_lineFunction_of_ne_zero`.
    Check the constant case over the integers. For the nonzero case,
    remember that `x ↦ 2 * x` misses every odd integer.
  - [Secant.lean](Aim/Analysis/Calculus/SingleVariable/Secant/Secant.lean)
    covers `secantFunction_apply`, `mem_secantGraph_iff`, `range_secantGraph_of_eq`,
    `left_mem_secantGraph` and `secantSlope_add`. Distinguish identities for
    a given slope from steps that require division in the field.
- **Completion condition:** record the hypothesis decision for each statement,
  weaken those supported by the ring interface, and explain any retained
  field assumptions. Check the generalized statements at the integer type
  and rebuild the geometry and calculus aggregators.

## ANA-001 — Light metric topology, then analysis, concrete linear algebra and ODE

- **Calculus scaffolds:** [Secant](Aim/Analysis/Calculus/SingleVariable/Secant/Secant.lean),
  [DifferenceEquation](Aim/Analysis/Calculus/DifferenceEquation/DifferenceEquation.lean),
  [Limit](Aim/Analysis/Calculus/Limit/Limit.lean), and
  [Derivative](Aim/Analysis/Calculus/Derivative/Derivative.lean) are exported
  by [CalculusAggregator](Aim/Analysis/Calculus/CalculusAggregator.lean).
  [LineGraphs.lean](Aim/Geometry/AnalyticGeometry/Lines/LineGraphs.lean)
  relates the graph and coordinate descriptions of lines. A secant shares
  two distinct ordered pairs with a graph. For `f : Function A B` over a
  field, `Function.isSecantOf_iff_exists_secantGraph` characterizes all
  secants by the interpolants through distinct inputs (Herman 2.1).
  [PlaneGraph.lean](Aim/Geometry/AnalyticGeometry/PlaneGraph.lean) places
  real graph points in `R2 R`. The scope `Aim.R2` selects the
  [Euclidean metric](Aim/Analysis/Euclidean/Euclidean.lean) and its topology.
  [LineDistances.lean](Aim/Geometry/AnalyticGeometry/Lines/LineDistances.lean)
  includes the graph-point distance formula and closedness of lines.
  The statements are learner exercises. The
  [previous version](Aim/Analysis/Calculus/SingleVariable/Secant/Secant.lean.old)
  is archived alongside the new file (earlier notes Q671 and Q673).
- **Calculus divided by the domain of the function (29 December 2026, the
  user's choice "By domain").**
  [SingleVariable/](Aim/Analysis/Calculus/SingleVariable/SingleVariableAggregator.lean)
  holds the calculus of functions of one variable, `F → F`, and
  [Secant.lean](Aim/Analysis/Calculus/SingleVariable/Secant/Secant.lean) was
  moved into it. Nothing is built for curves (`F → V`) or for functions of
  several variables (`V → W`), and no folder is made for them. `lake build`
  (422 jobs) and the conventions check (455 files) pass. Notes Q678 and Q679.
- **Learning plan extended (25 December 2026).** [From the real line to
  curves, surfaces and manifolds](architecture/analysis-through-curves.md)
  continues the order of 14 December below. Keep the first pass through
  intervals and balls small. Develop point-set topology on the line,
  revisit sequences and derivatives in charts, and study curvature first
  on curves with one real parameter. The guide gives the reading order
  and exercises. The startup milestone and Lean scope here are unchanged.
- **Restored (10 December 2026, at the user's word, "Yes restore and
  merge"):** the commit `bdd31a5`, left on no branch by the reset of main to
  `origin/main` that morning, is merged back (`59a0fce`). The uncommitted
  work of 9 December was put back from the record of the session: three
  proofs and three statements in
  [Theorems/Relation.lean](Aim/Relations/Relation/Theorems/Relation.lean), the notes
  Q82 to Q97, the wording rule for "image" and "codomain" in
  `conventions.json` and in the relations design, and the backlog entries
  dated 9 December.
- **Vectors and the first vector space (10 December 2026), at the user's
  word** ("The first vector space will be R2. Proper vector space and
  vector"): the vectors with `n` entries are `Vector F n`; the name `Tuple`
  is gone. The class is
  [Structures/VectorSpace.lean](Aim/Algebra/Structures/VectorSpace.lean), with
  Lean's own `SMul` and `•`.
  [VectorOperations.lean](Aim/Algebra/CoordinateSpace/VectorOperations.lean)
  holds `+`, `0`, `-`, subtraction and `•` entry by entry and the eight laws
  as theorems with holes for him (Johnston, Theorems 1.1.1 and 1.1.2, page
  6, and `1 • v = v`). [R2.lean](Aim/Algebra/CoordinateSpace/R2.lean) hands
  them to the law classes, to `AddCommGroup (R2 F)` and to
  `VectorSpaces.R2 : VectorSpace F (R2 F)`. The instances on every function
  type and `VectorSpace F F` are gone. The operations depend on no open
  proof (`#print axioms`); the laws of `R2` depend on the eight holes.
  Completion condition for the vector space: the eight proved.
- **Metric spaces reorganized (10 December 2026):** `Spaces/Tuples.lean` was
  split into
  [Metric/CoordinateDistances.lean](Aim/MetricSpaces/Metric/CoordinateDistances.lean)
  and
  [Spaces/MetricCoordinateSpaces.lean](Aim/MetricSpaces/Spaces/MetricCoordinateSpaces.lean).
  `Aim/MetricSpaces` states nothing about sequences, convergence or
  continuity: `ConvergesTo`, `IsCauchy` and their two statements are in
  [CantorBaire.lean](CantorBaire.lean), which stays outside the root imports.
  `Aim/NumberSystems/RealNumbers/` was outside them too until 21 December 2026.
- **Folders for normed spaces and Banach spaces (10 December 2026), at the
  user's word** ("Vector Spaces, and metrics. -> Add folders under Aim/ for
  NormedSpaces and BanachSpaces. Add folders under NormedSpaces call Norms
  and Spaces, And Spaces for Banach. add the boilerplate and wire in"):
  `Aim/NormedSpaces/` has `Norms/` with
  [Norm.lean](Aim/NormedSpaces/Norms/Norm.lean) and `Spaces/` with
  [NormedSpaces.lean](Aim/NormedSpaces/Spaces/NormedSpaces.lean);
  `Aim/BanachSpaces/` has `Spaces/` with
  [BanachSpaces.lean](Aim/BanachSpaces/Spaces/BanachSpaces.lean). Each file
  has a header, a module docstring and an empty `namespace Aim`; none has a
  declaration. Each folder has its aggregator, and `Aim.lean` imports
  [NormedSpacesAggregator](Aim/NormedSpaces/NormedSpacesAggregator.lean) and
  [BanachSpacesAggregator](Aim/BanachSpaces/BanachSpacesAggregator.lean)
  after topology. Imports: `Norm.lean` takes the vector space and the
  structure `Metric`; `NormedSpaces.lean` takes `Norm.lean` and the class
  `MetricSpace`; `BanachSpaces.lean` takes `NormedSpaces.lean`. The
  docstrings were written from Ó Searcóid, *Metric Spaces*, Definition
  1.7.1, Theorem 1.7.2 and Definition 1.7.3 (pp. 16 and 17) and the
  definition of complete on p. 167, read in the library that day. This
  places the two subjects at the top level of `Aim/`, where the table of
  6 December had them under `Aim/Analysis/`. Not decided: how the class of
  a normed space is written (the form that stores its metric is still
  recommended and not confirmed), a source for the definition of a Banach
  space, and where Cauchy sequences and completeness go (they are in
  `CantorBaire.lean`, outside the root imports). Inner-product and Hilbert
  spaces have no folder. This is layout only: it adds no statement and is
  not a step in the order of work. Evidence: `lake build` (217 jobs),
  `check_conventions.py` PASS (240 files) and `build_notation.py --check`.
  **Later the same day the user wrote the structure `Norm X R`** in
  [Norm.lean](Aim/NormedSpaces/Norms/Norm.lean), for
  `[OrderedField R] [AddCommGroup X] [VectorSpace R X]`, with the three
  axioms of Definition 1.7.1. At his word ("lets give it the math lib
  names") Claude renamed its fields: `norm`, `norm_nonneg`, `norm_smul`,
  `norm_add_le` are Mathlib's names, and `norm_eq_zero_iff` is Mathlib's
  `norm_eq_zero` with `iff` by the project's rule for `↔` statements.
  It adds no proof hole and nothing is stated about a norm yet. Notes Q117
  to Q119.
- **Direction for normed and Banach spaces (10 December 2026), by the
  user:** "for right now I think we are good my way, because I havent read
  about fitlers etc...As we progress we will tidy up" and "will allow
  deviation for the stuff post analysis as I am still very much wip
  learning it". So `Norm X R` stays a structure that lists the norm axioms,
  and the material after analysis may deviate from Mathlib's form until he
  has learned more. He also said he likes Mathlib's normed field and the
  metric stored with the norm ("because norm_induces metric"), and that he
  "had wanted a theorem like induced_metric"; that theorem is Ó Searcóid,
  Theorem 1.7.2. None of the three is written, and his words do not ask
  for them now. The form of a normed space that stores its metric stays as
  it was: recommended on 7 December, liked on 10 December, not written.
  Notes Q120 to Q122.
- **Induced metric, normed space and `R2` (10 December 2026), at the user's
  word** ("add induced metric and o searcoid theorem ... Also add Naormed
  space (will be a vectorspace -w- a norm. And of course R2 will be our
  default one"). Written by Claude, with the proofs left to him:
  - `Norm.inducedMetric` in [Norm.lean](Aim/NormedSpaces/Norms/Norm.lean):
    from a `Norm X R`, the `Metric X R` with `dist x y = norm (x + -y)`
    (Ó Searcóid, Theorem 1.7.2 and Definition 1.7.3). The five metric
    axioms are open. All five were proved in a scratch file, so each is
    provable as stated; that proof rests on one open proof of the project,
    `zero_le_one`. The difference is `x + -y` because an abelian group has
    no `Sub` here.
  - The class `NormedSpace X R` in
    [NormedSpaces.lean](Aim/NormedSpaces/Spaces/NormedSpaces.lean): the norm
    and its four axioms, with the names and statements of `Norm`; `R` is an
    `outParam`; `norm` is exported; `NormedSpace.toNorm` gives the `Norm`.
    No open proof. The class stores no metric, and no instance makes a
    normed space a metric space: neither was asked for.
  - `NormedSpaces.R2` in
    [NormedR2.lean](Aim/NormedSpaces/Spaces/NormedR2.lean):
    `NormedSpace (R2 F) F` with the Euclidean norm `Vector.euclideanNorm`
    (Example 1.7.4). The four axioms are open and were not proved in
    scratch; the triangle inequality needs Cauchy–Schwarz. The Euclidean
    norm is Claude's choice of "default"; the user named the space, not the
    norm. The file imports `Aim/Analysis/Euclidean`.
  Completion condition: the nine holes proved. Evidence: `lake build`
  (218 jobs), `check_conventions.py` PASS (241 files), and a scratch fit
  check (`norm v` on `R2`, `norm v = Vector.euclideanNorm v` by `rfl`, the
  induced metric of `R2`). `proof_status.py` counts 411 of 872 with a hole.
  Notes Q123.
  Tracked from here on as NORM-001, with the points for him to check.
- **A file for vector examples (10 December 2026), at the user's word**
  ("where do we put examples for vector math", then "Yes, create it"):
  [Examples.lean](Aim/Algebra/CoordinateSpace/Examples.lean) in
  `Aim/Algebra/CoordinateSpace/`, after his
  `Aim/Topology/Topology/Examples.lean`. It has a header, a module
  docstring and an empty `namespace Aim`, no declaration, and the
  aggregator imports it. It is for `+`, `•`, the dot product and the cross
  product; examples with lengths or norms go in `Aim/Analysis/Euclidean`.
  The examples are his to write. Evidence: `lake build` (219 jobs) and
  `check_conventions.py` PASS (242 files). Notes Q131 and Q132.
- **`R3` as a vector space, and a section for it in the examples
  (10 December 2026), at the user's word** ("Can we make a section in the
  examples for say R3 examples and have a R3 vectorspace so every thing is
  alread r3?"): [R3.lean](Aim/Algebra/CoordinateSpace/R3.lean) gives
  `AddCommGroup (R3 F)` and `VectorSpaces.R3 : VectorSpace F (R3 F)`, in
  the way `R2.lean` does. It proves nothing and adds no hole: it hands
  over the same eight theorems of `VectorOperations.lean`, so the laws of
  `R3` rest on the same eight holes as those of `R2`. `Examples.lean` has
  the section `R3Examples`, with `F`, two vectors `v w : R3 F` and two
  scalars `a b : F` declared once by `variable`, and it now imports
  `Aim/Algebra/Numerals.lean`, without which a number such as `3` was not
  accepted. The section uses `variable` at his request; theorems keep
  their binders written out. Evidence: `lake build` (220 jobs),
  `check_conventions.py` PASS (243 files), and six examples compiled in
  scratch inside a copy of the section. Notes Q133.
- **A local notation `vec3` in that section (10 December 2026), at the
  user's word** ("Yes, add it", to the notation of notes Q134):
  `local notation "vec3" => @R3.mk F _`, so that a vector written with
  numbers needs no type there: `(vec3 1 2 3 + vec3 4 5 6) 0 = 1 + 4`. It
  exists only inside `R3Examples`. The name `vec3` was Claude's
  placeholder and he has not chosen one; it is not entered in
  `Aim/Common/conventions.json`, being local to one section of examples.
  Evidence: `lake build` (220 jobs), `check_conventions.py` PASS (243
  files), and seven examples compiled inside a copy of the file. Notes
  Q135.
- **The entry of a vector written `v[i]` (10 December 2026), at the user's
  word** ("is there any way to get [i] notion for vectors?", then "Yes,
  add it"): an instance of Lean's own class `GetElem` for `Vector F n`, in
  [CoordinateSpace.lean](Aim/Algebra/CoordinateSpace/CoordinateSpace.lean)
  beside `Vector`. `v[i] = v i` by `rfl`; a position out of range is
  refused. A row is added to the deviations table of
  `Aim/Common/conventions.json` and `Notation.tex` is regenerated. Not
  added, because not asked: a bridge theorem `v[i] = v ⟨i, h⟩` for `rw`,
  and no existing statement was rewritten with the bracket; the theorems
  of `VectorOperations.lean` keep `v i`. **Open, and his:** the full
  `lake build` fails at one line he wrote in `Examples.lean`,
  `example (h : v 0 = a) : v[0] = a := by rw [h]`, because `rw` matches by
  spelling. Evidence: every module except `Examples.lean` and the two
  aggregators above it builds (219 jobs); `check_conventions.py` PASS (243
  files); `build_notation.py --check` up to date; a copy of his file with
  that line closed by `exact h` compiles, and so does a copy of
  `tests/CoordinateSpace.lean`. Notes Q136 and Q137.
  **Closed the same day, at his word** ("Yes, fix it"): that example now
  ends `exact h`, with a comment saying why `rw [h]` does not close it.
  Evidence: `lake build` (220 jobs) passes, `check_conventions.py` PASS
  (243 files), `tests/CoordinateSpace.lean` compiles. Notes Q138.
- **Topology cleared (10 December 2026), at the user's word** ("I want the
  extras in topology to be cleared"): the 17 statements about interior,
  closure and boundary and the file `Product.lean` (the product topology on
  `Fin n → X`), with the one Euclidean statement that used it, are removed.
  The definitions `IsClosed`, `interior`, `exterior`, `closure` and
  `boundary` stay in
  [TopologicalSpace.lean](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean)
  because the ball and diameter statements cite them.
- **Balls cut back (10 December 2026), at the user's word** ("remove the
  notation and everything after the proven open balls park in a file
  unconnected to project"):
  [MetricBalls.lean](Aim/MetricSpaces/Spaces/MetricBalls.lean) now holds
  `openBall`, `closedBall` and the five proved lemmas about open balls, and
  has no open proof. The 18 open statements that followed are in
  [MetricBallsParked.lean](MetricBallsParked.lean) at the root, which nothing
  imports. The notation `B[M](x, r)` and its closed form are removed
  everywhere; a ball is written `openBall x r`. (Changed 15 December
  2026, at the user's word: a ball has notation again, `B(x, ε)` and
  `B[x, ε]`; see "Ball notation" under the
  real-line entries below.) How the metric-space
  statements are to be put on the pair is under discussion (notes Q100);
  diameters in [MetricSubsets.lean](Aim/MetricSpaces/Spaces/MetricSubsets.lean)
  (14 open) are untouched apart from the notation.
- **The pair is kept (10 December 2026), decided by the user** ("I was
  playing around with the bundles because it let me defin thing sort of
  tuple like"; then "Yes, make the two changes"):
  [BundledMetricSpace.lean](Aim/MetricSpaces/Spaces/BundledMetricSpace.lean)
  has an instance that makes the carrier of a pair a metric space, and the
  named spaces `realLine`, `maxSpace`, `taxicabSpace` and `euclideanSpace`
  are `def`, not `abbrev`, so the instance is found on their points. The
  class on the type (7 December) and the pair now stand side by side; notes
  Q99.
- **Order decided by the user (10 December 2026):** "Distance and balls
  first its all distance". Balls
  ([MetricBalls.lean](Aim/MetricSpaces/Spaces/MetricBalls.lean)) and distance
  (bounded sets, diameter, distance between sets, in
  [MetricSubsets.lean](Aim/MetricSpaces/Spaces/MetricSubsets.lean)) come
  before boundary, closure, interior and exterior. No definition of those
  four with the distance exists yet; Ó Searcóid 3.1.1 and 3.6.1 are the
  source read for them (notes Q103, Q104).
- **Fit check (10 December 2026):**
  [tests/MetricFit.lean](tests/MetricFit.lean), imported by nothing. A closed
  ball contains the open ball, is bounded and, over a complete ordered
  field, has a diameter; on the real line the closed ball about `0` of
  radius `1` has diameter `1 + 1`. The general result rests on no open
  proof; the real-line one rests on the open proofs under the real line
  (notes Q105). Added the same day: on the real line a furthest element of
  that closed ball from the open ball exists, because every element of the
  closed ball is at distance `0` from the open ball; in a metric space in
  general the statement is false (counterexample by hand, notes Q106).
  Last part: `1 / n` converges to `0` and is a Cauchy sequence on the real
  line over a complete ordered field; the Archimedean property is proved
  there for Lean's `Nat`, because
  [Archimedean.lean](Aim/Algebra/Archimedean.lean) has it only as a class
  for the project's natural numbers, with its theorems in comments (notes
  Q110).
- **Deferred: the supremum and infimum of the empty set.** The user's
  remark of 10 December ("defining sup 0", corrected by him: "I meant
  sup/inf of empty set if we do reals"). Revisit when the real numbers are
  constructed. Until then diameter and distances stay relations (`IsDiam`,
  `IsSetDistance`, `IsPointDistance`). Notes Q80, Q104.
- **Sequences are indexed by the project's natural numbers (10 December
  2026), decided by the user** ("We will use ours."): a sequence is a
  function `N → X` for a system of natural numbers `N`, not a function on
  Lean's `Nat`. Checked in a scratch file first: the sequence part of
  [tests/MetricFit.lean](tests/MetricFit.lean) restated for `N`, with
  `1 / n` convergent and a Cauchy sequence (notes Q115). Not decided: the
  cast. `natCast` of [Archimedean.lean](Aim/Algebra/Archimedean.lean) rests
  on the open `recursion` of
  [Recursion.lean](Aim/PeanoSystem/Theorems/Recursion.lean); the cast
  through Lean's `Nat`, `↑(toLeanNat n)`, rests on no open proof. Nothing
  is written under `Aim/`; the test file still uses Lean's `Nat`.
- **One sequence, 26 December 2026.** The two definitions of a sequence in the
  next two entries are replaced by one, in
  [Aim/Sequences](Aim/Sequences/Sequences.lean); see SET-011. The two Cauchy
  conditions remain.
- **A sequence and a Cauchy sequence, twice (14 December 2026), at the
  user's word** ("Define a sequence and a cauchy sequence in
  Aim/Analysis/Sequences/ Sequences.lean and CauchySequences.lean ... These
  sequences are absolute value sequences. In MetricSpaces create a Sequence
  folder and inside it a CauchySequence.lean file. We will study sequenes
  in and out of metric spaces. Hence the seperation/duplication"). Written
  by Claude; three definitions, no statement and no open proof:
  - `Sequence N X`, an `abbrev` for `N → X` with `[NaturalNumbers N]`, in
    [Sequences.lean](Aim/Sequences/Sequences.lean), which was
    moved there from `Aim/Analysis/Sequences.lean`;
  - `Sequence.IsCauchy`, for a sequence in an ordered field, with
    `abs (a m - a n) < ε`, in
    [CauchySequences.lean](Aim/Analysis/Sequences/CauchySequences.lean);
  - `MetricSpace.IsCauchy`, for a sequence `a : N → X` in a metric space,
    with `dist (a m) (a n) < ε`, in
    [CauchySequence.lean](Aim/MetricSpaces/Sequence/CauchySequence.lean).
    It does not import `Aim/Analysis`.

  Each folder has its aggregator, imported by
  [AnalysisAggregator](Aim/Analysis/AnalysisAggregator.lean) and
  [MetricSpacesAggregator](Aim/MetricSpaces/MetricSpacesAggregator.lean).
  The index is the project's natural numbers, as decided above. Sources
  read in the library: Abbott, *Understanding Analysis*, Definitions 2.2.1
  (p. 42) and 2.6.1 (p. 66); Sutherland, Definition 6.27 (p. 68);
  Ó Searcóid, Definition 6.8.1 (p. 94), whose form with balls and tails is
  not written. Claude's choices, not decided by the user: `abbrev` and not
  `def`; the class on `Sequence`; `Sequence N X` for any `X`; the two
  names; that the metric file holds the definition and not only a header.
  They are listed in the working notes, Q305. Not written and not agreed:
  convergence, completeness, a theorem joining the two notions (on the
  real line it closes by `Iff.rfl` in scratch), and "a convergent sequence
  is a Cauchy sequence". This is not a step in the order of work and does
  not lift the parking of metric spaces. Evidence: `lake build` (233
  jobs), `check_conventions.py` PASS (255 files),
  `build_notation.py --check`; `proof_status.py` unchanged at 608 of 941
  proved.
- **A sequence in the metric folder too (14 December 2026, later), at the
  user's word** ("There will be a cauchy and sequence definition in bothe
  Analysis/Sequences and in MetricSpace / sequences. Analysis books do them
  first in Analysis and only later cover them in metric. So duplication is
  ok."). This settles two of the choices above: the metric file holds its
  definition, and the duplication is his decision. Written by Claude:
  `MetricSpace.Sequence N X`, an `abbrev` for `N → X` with
  `[NaturalNumbers N]`, in
  [Sequence.lean](Aim/Sequences/Sequences.lean);
  `MetricSpace.IsCauchy` now takes `a : Sequence N X`, which there is this
  one. The metric folder still does not import `Aim/Analysis`. Source read:
  Ó Searcóid, Definition B.18.1 (p. 268). Claude's reading, not his words:
  that "there will be" asked for the definition now; the name
  `MetricSpace.Sequence`; the file name `Sequence.lean`. A cost: where both
  `Aim` and `Aim.MetricSpace` are opened, the bare name `Sequence` is
  ambiguous and Lean refuses it. Evidence: `check_conventions.py` PASS (256
  files) and `build_notation.py --check`. **The project's `lake build`
  fails**, at `Aim/OrderTheory/Intervals.lean:222`
  (`Unknown constant Aim.Set.le_iff_subset`), a line of the proof of
  `Icc_subset_Icc_iff` that the user is writing; `Aim/MetricSpaces` imports
  that file, so the new files were not built in the project. They were
  built in a scratch copy of the project with that one line removed
  (234 jobs, success), where a fit check also compiles. Notes Q306.
- **Still not decided from the review of 10 December (notes Q79):** whether
  `RealNumbers` is used or deleted; how the metric-space statements go on
  the pair (notes Q100). Evidence for the entries above: `lake build` (206 jobs),
  `check_conventions.py` PASS (228 files), `build_notation.py --check`, and
  `CantorBaire.lean` and `tests/CoordinateSpace.lean` compile.

- **Progress (10 December 2026):** elementary ball, diameter, and set-distance
  statements are in [MetricBalls](Aim/MetricSpaces/Spaces/MetricBalls.lean)
  and [MetricSubsets](Aim/MetricSpaces/Spaces/MetricSubsets.lean).
  [CantorBaire.lean](CantorBaire.lean) is a separately checked exercise file
  for countable constructions and complete metric spaces, outside the root imports.

- **Progress (9 December 2026):** [coordinate algebra](Aim/Algebra/CoordinateSpace/CoordinateSpace.lean),
  [bundled metric spaces](Aim/MetricSpaces/Spaces/BundledMetricSpace.lean) (the sequences moved out on 10 December),
  and [coordinate norms and metric bundles](Aim/Analysis/Euclidean/Euclidean.lean)
  now have Lean definitions. The law statements include learner exercises.

- **Discussion (6 December 2026):** [spaces and Euclidean notes](architecture/spaces-and-euclidean-notes.md)
  records the intended notes, the shared coordinate-space idea, the six
  source books (Sutherland sets the order for metric spaces, Johnston for
  linear algebra; Ash was added to the metric-space reading later that day), and the organization settled that day: no `Spaces/`
  folder, vector spaces and `Rn` under algebra, the metric apart from
  topology (changed on 7 December 2026, see the design change below), and
  separate `MetricSpace` and `TopologicalSpace` namespaces.
  It separates what the user decided from what is recommended and what is
  open, and its last section lists the questions for the implementation
  discussion. It is a discussion snapshot, not authorization to write
  definitions or statements.
- **Design change (7 December 2026):** the user replaced the pair design of
  a metric space ("a metric space is the pair `(X, d)`", with the set as the
  field `carrier`), judging that it would force a rewrite later. Decided by
  the user that day: the set of points is a type and the structure is a
  class on it; a subset becomes a set of points through one coercion, so an
  interval, a relation or a graph can be a space; a topology is
  `IsTopology T` and a topological space is a set with a topology specified
  (Munkres p. 76, Sutherland Definition 7.1); a metric space carries its
  topology, filled in from the distance unless given, which closes the
  diamond for subsets and products; `MetricSpace.IsOpen` and
  `TopologicalSpace.IsOpen` stay two definitions joined by a stated
  theorem; a vector space is `[AddCommGroup V] [VectorSpace F V]`.
  Recommended and not confirmed: `IsMetric d` beside the class, a normed
  space that carries its metric, and writing only what step 1 needs now.
  The record, the reasons, what was set aside and the Lean that was
  compiled are in
  [Decisions of 7 December 2026](architecture/spaces-and-euclidean-notes.md#decisions-of-7-december-2026).
  Tested later the same day at the user's request, before accepting the
  design: tuples `Fin n → F` with coordinate algebra and no distance; the
  Euclidean, max and taxicab norms on them, each on a name of its own for
  the tuples; the product topology on tuples; a coordinate system as a
  linear bijection with the tuples, and a chart. All of it compiled on the
  design. The test changed one thing: the scalar field of a normed space
  is fixed by the space (an `outParam`). It left two choices open for the
  user: plain names or sealed structures for the spaces on tuples, and
  whether those spaces store the product topology. These are findings, not
  decisions; see
  [Tuples and coordinate systems](architecture/spaces-and-euclidean-notes.md#tuples-and-coordinate-systems).
  Last test that day, also at the user's request: the sequence `1/n` as a
  Cauchy sequence that converges on the line and has no limit in `(0, 1]`,
  the supremum `1` and infimum `0` of its set of terms, and the diameter
  of a ball (at most `2r`, and exactly `2r` on the line). All of it
  compiles on the design, with `IsLUB` and `IsGLB` from
  [Bounds.lean](Aim/OrderTheory/Bounds/Bounds.lean) and Lean's `Nat` as the index.
  One statement was proved in full (two points of a ball of radius `r` are
  less than `r + r` apart); it still depends on the open lemma
  `add_lt_add_of_lt_of_le`. See
  [Sequences, bounds and the diameter](architecture/spaces-and-euclidean-notes.md#sequences-bounds-and-the-diameter).
  Evidence: one scratch file with all of it compiled against the project
  with Lean 4.32.1; it has 80 `sorry`s, with stand-ins for the finite sum,
  the finite maximum and the square root, and its equalities between
  instances are proved; the file is copied into the notes. No file under
  `Aim/` was changed, so
  [Metric.lean](Aim/MetricSpaces/Metric/Metric.lean) still holds the
  structure `Metric X R` and `lake build` was not rerun. The design is a
  record, not authorization to write the definitions; the vector space and
  the normed space are not in the order of work.
- **Sequence for step 1 (7 December 2026):** the designs were merged into
  `main` and the user set the order for laying in the definitions:
  topology and topological space, then the metric space, then the vector
  space, "to get things laid in to start proving". The order of work
  records this as parts 1a, 1b and 1c of step 1. Part 1a is written by the
  user in [Topology/Topology.lean](Aim/Topology/Topology/Topology.lean) and
  [TopologicalSpaces/TopologicalSpace.lean](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean)
  (the folder was renamed from `TopologicalSpace/` that day). Part 1b is
  written, at the user's request by Claude, in
  [Spaces/MetricSpaces.lean](Aim/MetricSpaces/Spaces/MetricSpaces.lean):
  `TopologicalSpace.BallOpen`, `TopologicalSpace.ofDist`, the class
  `MetricSpace` and the instance `MetricSpaces.RealLine`, whose distance is
  `absolute_value_metric` and whose topology is `TopologicalSpaces.RealLine`.
  The structure `Metric` was kept, not replaced. Evidence:
  `lake build Aim.MetricSpaces.MetricSpacesAggregator Aim.Topology.TopologyAggregator`
  succeeds; two fields are `sorry` (`ofDist.isTopology`,
  `RealLine.isOpen_iff_ballOpen`). Part 1c is not written.
- **Metric positivity lemmas (8 December 2026):** added `Metric.dist_pos_of_ne`
  and `Metric.dist_pos` in [Metric.lean](Aim/MetricSpaces/Metric/Metric.lean),
  with both proofs filled in at the user's request. The targeted build
  `lake build Aim.MetricSpaces.Metric.Metric` and conventions check pass.
  The real-line instance now chooses the minimum endpoint distance as its
  radius and uses `dist_pos_of_ne` for positivity; ball containment and the
  reverse implication remain learner exercises. The metric-spaces aggregator
  build and conventions check pass.
- **Bounded-function distance (8 December 2026):**
  [FunctionSupremumDistance.lean](Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean)
  defines bounded functions on the closed unit interval and their supremum
  distance over a complete ordered field. The structure
  Boundedness uses `BddAbove` from `OrderTheory/Bounds.lean` on the set of
  absolute values. `function_supremum_distance_metric` supplies this distance; supremum existence
  and its five metric axiom proofs remain learner exercises.
- **Four files added by the user (8 December 2026):**
  [MetricBalls.lean](Aim/MetricSpaces/Spaces/MetricBalls.lean),
  [MetricSubsets.lean](Aim/MetricSpaces/Spaces/MetricSubsets.lean),
  [MetricPointLike.lean](Aim/MetricSpaces/Spaces/MetricPointLike.lean) and
  [MetricIsometries.lean](Aim/MetricSpaces/Spaces/MetricIsometries.lean).
  At his request each has a header, a module docstring and an empty
  `namespace Aim`, and is imported by
  [SpacesAggregator.lean](Aim/MetricSpaces/Spaces/SpacesAggregator.lean).
  None has a declaration. `MetricPointLike.lean` is for point functions and
  pointlike functions (Ó Searcóid, *Metric Spaces*, section 1.2), which he
  had not met before and is keeping in a file of their own;
  `MetricIsometries.lean` is for isometries (section 1.4). Both docstrings
  were written from the book. `MetricBalls.lean` is meant for the open ball
  (step 9) and for a toolkit of theorems that return a positive radius; a
  draft list of twelve statements, compiled in a scratch file, is Q34 of
  [NOTES.md](Aim/Topology/Topology/NOTES.md). Whether those statements are
  written, and who proves them, is not decided.
- **Status:** active since 6 December 2026 (sequence revised by the user on
  5 December 2026). The folder layout is in place and the implementation
  discussion has been held. The user writes the definitions, statements and
  proofs, one step at a time, in the order of the list named under "Order
  of work" below; Claude verifies and coaches and does not write into
  `Aim/` unless asked.
- **Order of work (14 December 2026, later), by the user:** "we won't be
  able to make much progress in metric spaces. We need to bo bounds
  extremals and sups in R in analysis. Then the lite topology of the real
  line then sequences then metric sequences. I think that is the proper
  order". This replaces the entry "Resumed" below as the next work.
  1. Bounds, extrema and suprema on the real line, in analysis: the 35
     analysis items of BND-001. None is written in Lean.
  2. The light topology of the real line. Scope, by the user the same
     day: "the topology of the real line will be from intervals to balls
     and metric open sets. No topology per-se." So: an interval, a ball
     on the line, a set open by balls. No `TopologicalSpace`, no
     statement about a topology.
  3. Sequences. `Sequence` and `Sequence.IsCauchy` are defined
     (`Aim/Sequences/`, `Aim/Analysis/Sequences/`); convergence is not, and nothing is
     stated.
  4. Sequences in a metric space. `MetricSpace.IsCauchy` is defined
     (`Aim/MetricSpaces/Sequence/`); nothing is stated.
  **Folder for stages 1 and 2 (14 December 2026), at the user's word**
  ("Yes, create it"): `Aim/Analysis/RealLine/`, with
  [Bounds.lean](Aim/Analysis/RealLine/Bounds/Bounds.lean) (stage 1),
  [Balls.lean](Aim/Analysis/RealLine/Balls.lean) and
  [OpenSets.lean](Aim/Analysis/RealLine/OpenSets.lean) (stage 2), and
  [RealLineAggregator.lean](Aim/Analysis/RealLine/RealLineAggregator.lean),
  imported by the analysis aggregator. Each file has a header, a module
  docstring and an empty `namespace Aim`; none has a declaration. Rule of
  the folder: it imports order theory and algebra, nothing from
  `Aim/Topology/` or `Aim/MetricSpaces/`. It stays beside
  `Aim/Analysis/Euclidean/` and is not under an `Rn` folder (notes Q321,
  Q322). Evidence: `lake build Aim.Analysis.RealLine.RealLineAggregator`
  (48 jobs) and `Aim.Analysis.AnalysisAggregator` (84 jobs);
  `check_conventions.py` PASS (260 files); a walk of the imports reaches
  47 modules, none under `Topology` or `MetricSpaces`. Layout only: it
  adds no statement.
  Not decided: who writes the statements, and whether the instance
  `MetricSpaces.RealLine` moves to a joining file once `OpenSets.lean`
  has its theorem.
  **Ball notation (15 December 2026), at the user's word** ("use the same
  notation for metric Balls as for Neighborhood"): his neighborhood
  notation is `V(ε, a)`, radius first, followed by the proof `hε`.
  [MetricBalls.lean](Aim/MetricSpaces/Spaces/MetricBalls.lean) now has
  `B(x, ε)` for `openBall x ε` and `B[x, ε]` for `closedBall x ε`: center
  first, radius second. (First written radius first, `B(r, x)`, to match
  `V(ε, a)`; changed the same day at his word, "My bad, The Ball should
  be B(r,e)", read by Claude as center then ε and confirmed by him
  ("Yes, center first"); notes Q340.) The closed form is Claude's choice, not asked for by name. No statement is
  rewritten: Lean reads and prints the notation, and `openBall x r` is
  still accepted. Two rows added to the deviations table of
  `conventions.json` (`V(ε, a) hε`; `B(x, ε), B[x, ε]`), `Notation.tex`
  regenerated. Sutherland, Definition 5.27, page 51, read for the book's
  form `B_r(x)`. Evidence: `lake build` of the metric and analysis
  aggregators (96 jobs), `tests/MetricFit.lean` and
  `tests/CoordinateSpace.lean` compile, `check_conventions.py` PASS (262
  files), no `B(` or `B[` was in the Lean sources before. Not changed:
  the parked file at the root, which nothing imports. Notes Q339.
  **A `Bounds` folder in the real line (15 December 2026), at the user's
  word** ("Make a Bounds folder, move Bounds in there, then add a
  BoundsAlgebra.lean. It is time"): `Aim/Analysis/RealLine/Bounds/` holds
  [Bounds.lean](Aim/Analysis/RealLine/Bounds/Bounds.lean) (moved; `IsSup`,
  `IsInf`, `exists_isSup`, `exists_isInf`) and the new
  [BoundsAlgebra.lean](Aim/Analysis/RealLine/Bounds/BoundsAlgebra.lean)
  (header, docstring with the BND-001 list, empty `namespace Aim`; no
  declaration). No aggregator in the subfolder, as in
  `Aim/OrderTheory/Bounds/`: the real-line aggregator imports both files.
  `conventions.json` points to the new path and `Notation.tex` is
  regenerated. Evidence: `lake build Aim.Analysis.AnalysisAggregator`
  (85 jobs), `check_conventions.py` PASS (262 files),
  `build_notation.py --check`; the folder reaches 48 modules, none under
  `Topology` or `MetricSpaces`.
  **Proved by the user by 15 December 2026:** the five statements of
  [Balls.lean](Aim/Analysis/RealLine/Balls.lean) (its completion
  condition below is met: `proof_status.py` counts 5 of 5, and the build
  above succeeds) and the two of `Bounds.lean`. Three of the five in
  `Balls.lean` rest on `abs_lt_iff`, `abs_sub_lt_iff` and
  `eq_of_forall_pos_abs_sub_lt`, which are open.
  **The Completeness Property in analysis (15 December 2026), at the
  user's word** ("we need 2.3.6 somewhere in analysis till we build R"):
  Bartle 2.3.6, page 39, read in the library, is an assumption in the
  book. The project already assumes it the same way, by the class
  `CompleteOrderedField` (the field `exists_isLeastUpperBound` of
  `IsOrderComplete`); no axiom is added.
  [Bounds.lean](Aim/Analysis/RealLine/Bounds/Bounds.lean) now states it with the
  analysis names: `exists_isSup` (2.3.6) and `exists_isInf` (the
  paragraph after it), both over `[CompleteOrderedField R]`, both open,
  his to prove; each is one line in scratch, from the class field and
  from `exists_isGLB`. Evidence: the file builds (34 jobs),
  `check_conventions.py` PASS (261 files), and the folder still reaches
  no file under `Topology` or `MetricSpaces`. Notes Q336.
  **`Balls.lean` set to the book (14 December 2026), at the user's word**
  ("Fix it to the book"): the user began the file with
  `EpsilonNeighborhood` and one statement. It now follows Bartle and
  Sherbert, *Introduction to Real Analysis*, 4th edition, section 2.2,
  page 35, read in the library: Definition 2.2.7 (his definition, kept
  with its proof argument `0 < ε`), the remark after it
  (`mem_epsilonNeighborhood_iff_sub`,
  `mem_epsilonNeighborhood_iff_lt_and_lt`), Theorem 2.2.8
  (`eq_of_forall_mem_epsilonNeighborhood`), with
  `mem_epsilonNeighborhood_iff` and his `self_mem_epsilonNeighborhood`
  (not in the book; its invented hypothesis removed). The notation
  `V[ε](a)` is corrected. Five statements, all open, his to prove; each
  was proved in a scratch copy. Examples 2.2.9 are not stated.
  Completion condition for the file's present content: the five proved.
  Evidence: analysis builds (84 jobs), `check_conventions.py` PASS (261
  files). Notes Q331.
  **Supremum and infimum (14 December 2026), by the user:** "In analysis
  we will refer to the LUB/GLB as sup/inf", and, asked whether that is
  wording only or also Lean names, "Abbrevs". Done the same day:
  `IsSup S a` and `IsInf S a` are `abbrev`s of `IsLUB S a` and
  `IsGLB S a` in [Bounds.lean](Aim/Analysis/RealLine/Bounds/Bounds.lean), over
  `[LE X]`; `conventions.json` has the notation entry and the two name
  pairs, and `Notation.tex` is regenerated. They add no proof hole.
  Lemma names keep `isLUB`. Evidence: `lake build
  Aim.Analysis.AnalysisAggregator` (84 jobs), `check_conventions.py`
  PASS (260 files), `build_notation.py --check`. Notes Q329.
  **Start recommended, not confirmed:** the 9 open lemmas of
  [Subtraction.lean](Aim/Algebra/Arithmetic/Subtraction/Order.lean),
  then the ε form of the supremum in `RealLine/Bounds/BoundsAlgebra.lean`, which
  compiles in scratch from `sub_lt_iff_lt_add`, `sub_pos`, lemmas already
  proved, and one identity not stated (`a - (a - b) = b`). Notes Q328. Seen that day: the ordered-field files the
  stage 1 proofs are expected to cite have open proofs
  (`Subtraction.lean` 9 of 9, `Halves.lean` 7 of 7, `Negation.lean` 12 of
  16, `Division.lean` 11 of 11, `AbsoluteValue.lean` 11 of 24); which
  item needs which lemma was not checked. Notes Q318.
- **Resumed (14 December 2026), by the user:** "I think we will move on
  to metric theory", after setting aside closure systems and chains
  (ORD-002). Where the folder stands that day:
  `lake build Aim.MetricSpaces.MetricSpacesAggregator` succeeds (68 jobs);
  `python scripts/proof_status.py --folder MetricSpaces --files` counts
  9 proved and 16 open of 25. Open:
  [MetricSubsets.lean](Aim/MetricSpaces/Spaces/MetricSubsets.lean), 14 of
  14; the field `isTopology` of `TopologicalSpace.ofDist` and two bullets
  of the instance `MetricSpaces.RealLine` in
  [MetricSpaces.lean](Aim/MetricSpaces/Spaces/MetricSpaces.lean); and
  [FunctionSupremumDistance.lean](Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean).
  The parking of 9 December below was about Ó Searcóid sections 1.2 to
  1.5; its trigger is not met (`Injective` and a set used as a type are
  not written). The order of 10 December above, "Distance and balls
  first", needs neither, so that is the part resumed. Found the same
  day: the unfinished proof of `MetricSpaces.RealLine` cites `lt_min`
  ([MinMaxComparisons.lean](Aim/OrderTheory/MinMaxComparisons.lean)) and
  `ne_of_gt` ([Preorder.lean](Aim/OrderTheory/Orders/Preorder.lean)), both
  open. Notes Q317.
- **Real-line metric (14 December 2026):** Both directions of
  `MetricSpaces.RealLine.isOpen_iff_ballOpen` are now proved in the
  [real-line instance](Aim/MetricSpaces/Spaces/MetricSpaces.lean).
  The targeted module builds. Its proof uses existing learner lemmas,
  including `lt_min` and `abs_sub_lt_iff`, whose proofs are still open.
- **Parked (9 December 2026), by the user:** "lets unfortuneatly park
  metric spaces and transition to relations then to functions". Sections
  1.2 to 1.5 of Ó Searcóid use the range and injectivity of a function, a
  set used as a type, and functions whose domain is a set; none of these
  is written, and he will not put them in before the function material is
  worked through. The work now is SET-001. Left as it is: Example 1.1.17
  in [FunctionSupremumDistance.lean](Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean)
  (the supremum's existence and the five metric axioms are open), and the
  empty files under `Aim/MetricSpaces/Spaces/`. The inventory of what each
  section needs is Q62 of [the working notes](Aim/Topology/Topology/NOTES.md).
  **Revisit trigger:** the function layer of SET-001 has `range`,
  `Injective`, a set used as a type and, if he still wants it, `Map`.
  Resume at Ó Searcóid section 1.2.
- **Order of work (6 December 2026):** the section "Order of work: the gaps
  sorted by dependence" of the
  [spaces and Euclidean notes](architecture/spaces-and-euclidean-notes.md)
  lists 58 steps across order, sets, sums, vectors, matrices and metric
  spaces, each needing only earlier steps. No step is done yet. The
  dependences are an estimate and were not compiled. On 7 December 2026
  steps 1, 9, 11 and 33 were reworded for the design of that day; the step
  numbers are unchanged and the dependences were not revisited.
- **Progress (7 December 2026), topology wiring:** the user's split into
  [Topology/Topology.lean](Aim/Topology/Topology/Topology.lean) and
  [TopologicalSpaces/TopologicalSpace.lean](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean)
  is wired through folder aggregators. All topology scaffolds have copyright
  headers, module documentation and `namespace Aim`; documentation links
  follow the new paths. No mathematical declarations or proofs were added;
  Subsequently the user added `IsTopology`; its collection-interface import
  and universe declaration are in place. Topological spaces and `IsOpen`
  remain unwritten, so step 1a is still incomplete.
- **Progress (6 December 2026), folder layout:**
  `Aim/Topology/MetricSpace.lean` moved to
  `Aim/MetricSpaces/MetricSpace.lean`,
  its `Distance` structure unchanged, and `Aim/Topology/` no longer imports
  it. (Later the same day the user moved that file to
  [Aim/MetricSpaces/Metric/Metric.lean](Aim/MetricSpaces/Metric/Metric.lean)
  and made an empty folder `Aim/MetricSpaces/Spaces/`; the folder `Metric/`
  has its own aggregator, which `MetricSpacesAggregator` imports.) The top-level `Aim/Vectors/` scaffold was retired into
  [Aim/Algebra/CoordinateSpace/CoordinateSpace.lean](Aim/Algebra/CoordinateSpace/CoordinateSpace.lean)
  (what works over any field) and the new
  [Aim/Analysis/Euclidean/Euclidean.lean](Aim/Analysis/Euclidean/Euclidean.lean)
  (what needs the order of the scalars); both are scaffolds with no
  declarations. The empty leftover folders under `Aim/Spaces/` were removed.
  The folder names were chosen when the folders were made and are not
  confirmed by the user. Evidence: `lake build` passes and
  `python scripts/proof_status.py` counts the same 266 of 586 declarations
  with a hole.
- **Revisit trigger:** addition on the natural numbers in NAT-001 is proved.
  Then begin light metric topology; do not require completion of ALG-001,
  RAT-001, natural-number multiplication, or the whole foundational backlog.
  **Trigger met on 5 December 2026** (NAT-001, order of work, step 2; the
  order, step 3, is proved as well). Begun on 6 December 2026 with the
  folder layout; see Status and Progress.
- **Scope and order:**
  1. Light metric topology over the project's complete ordered field `R`:
     intervals, distance on `R`, concrete `R^n`, Euclidean distance, balls,
     elementary open and closed sets, and diameter. No broad topology
     development in advance of use.
  2. Study analysis, concrete `R^n` linear algebra, and ODE together.
     Add definitions, LaTeX notes, and worked examples as the material is
     studied. Analysis is a refresher; ODE practice also refreshes
     computational differentiation and integration.
- **Linear algebra started (9 December 2026), by the user:** "I want to
  start studying Linear algebra". First section: Johnston 1.1, pp. 1–10,
  read that day. Needed for its exercises: the type of vectors, `+`, `•`,
  the zero vector, the negative, subtraction, Theorems 1.1.1 and 1.1.2.
  Not needed in Lean: head, tail, standard position. Name of the type:
  `Vector`, the user's choice that day ("I think vector is fine unless
  that breaks things"); Lean's own is then `_root_.Vector`, and the bare
  name is ambiguous after `open Aim`. Order chosen by the user later that
  day ("let's roll back a bit"): first the coordinate space with no
  algebra, then one, two and three entries, then the vector structure.
  Notes Q89, Q91 and Q95. This entry was lost in the reset of 10 December
  and put back that day; what the files hold now is in the entries of
  10 December under ANA-001.
- **Real-number contract (9 December 2026), at the user's request** ("add
  A RealNumbers.lean that is a Complete Ordered Field. Not all of R just a
  forward declaration"): `Aim/NumberSystems/RealNumbers/RealNumbers.lean`
  holds `class RealNumbers (R) extends CompleteOrderedField R` and nothing
  else, with its aggregator. On 10 December the user said to leave the
  files that the project does not import as they are, so nothing imported
  it. Since 21 December 2026, at the user's word, the class takes
  `[SetModel R]` and `NumberSystemsAggregator.lean` imports it, so the
  build and `scripts/CheckSetModels.lean` cover it (notes Q605). Open, for the user: whether statements about the real numbers take
  `[RealNumbers R]` or keep `[CompleteOrderedField F]`; `Rn` takes the
  second. Notes Q96.
- **Linear algebra sequence:** vectors and vector operations; lengths,
  angles and dot products; matrix operations; linear transformations;
  systems of linear equations; matrix inverses; subspaces; spans; linear
  independence; bases and rank. Start with coordinates over `R`, not an
  abstract vector-space hierarchy. All scalars are in `R` for now.
- **ODE sequence:** first-order homogeneous linear equations, separation,
  general/singular/trivial solutions and coefficient restrictions, initial
  value problems, then nonhomogeneous linear equations. Continue with
  separable equations, substitutions, exact equations, integrating factors,
  `y'' = f(y)`, direction fields and orthogonal families as studied.
  Record named equations and examples incrementally. Heat and wave equations
  are PDEs; recording their definitions does not commit to their solution
  theory. Logistic and predator-prey equations supply scalar/system examples.
  A design for the linear equations of Coddington's chapters 2 and 3 is
  recorded and deferred as ODE-001 (7 December 2026).
- **Existence and uniqueness:** for linear equations with continuous
  coefficients, use integrating factors, Riemann integration, FTC, and
  elementary differentiation/mean-value results. No sequences of functions
  are required for those proofs. Study uniform convergence and successive
  approximations when the later general existence/uniqueness chapter needs
  them, rather than building that infrastructure first.
- **Minimal infrastructure:** introduce finite indices/sums, coordinate
  operations, square roots, trigonometry, limits, derivatives and integrals
  only as the current definitions or examples require. Euclidean distance
  needs finite sums and square roots; exact ODEs need partial derivatives.
  Natural-number order/index facts are supplied as needed for sequences.
  Do not scaffold a large abstract hierarchy or solve learner proofs under
  this plan. Distinguish mathematical notes, Lean definitions, open proofs,
  and verified examples; underlying proof holes remain visible.
- **Completion condition:** the initial light metric-topology unit has
  definitions and examples in the notes, and each of the three parallel
  subjects has an initial set of definitions and worked examples, with
  sources and formalization status recorded. This is a startup milestone,
  not completion of the courses or a claim that all foundations are proved.
- **Dependencies and destinations:** the
  [field interface](Aim/Algebra/Structures/Field.lean),
  [order completeness](Aim/OrderTheory/Bounds/Completeness.lean),
  [intervals](Aim/OrderTheory/Intervals.lean),
  [metric interface](Aim/MetricSpaces/Metric/Metric.lean),
  [analysis](Aim/Analysis/AnalysisAggregator.lean), and
  [first-order ODEs](Aim/DifferentialEquations/ODE/FirstOrder/FirstOrder.lean).
  Concrete constructions of `R` can come later. Rational density still
  waits for a suitable rational interface (RAT-001); an Archimedean ordered
  field alone does not characterize the rationals.
- **Boundary:** no change to the Mathlib isolation policy is made here.
  Temporary Mathlib worked examples were discussed, but are not authorized
  by this roadmap update. No Lean declarations or LaTeX examples are added
  by this planning task.

## ANA-002 — Analysis by interval arithmetic, after Bridger

- **Status:** planned (15 December 2026, the user: "I want to study
  analysis also with interval arithmetic", and, asked whether as a form
  of completeness or as a construction of the reals, "Both. But
  complteness for right now").
- **Source:** Mark Bridger, *Real Analysis: A Constructive Approach
  Through Interval Arithmetic*, in the library. Read so far: the preface
  and parts of chapter 1.
- **Scope, in his order:**
  1. The form of completeness: a consistent and fine family of intervals
     has exactly one common point (Definition 1.7.5, Proposition 1.7.7,
     Theorem 1.7.10, pp. 60–62), stated over the project's classes.
  2. Later, the construction: a real number as a fine and consistent
     family of rational intervals (Definition 1.4.1, p. 39), with the
     interval arithmetic of section 1.1.
- **Completion condition, part 1:** the two definitions and the two
  statements are in the project and compile, and the proofs asked of
  whoever is to write them are closed; `lake build` and
  `python scripts/check_conventions.py` pass. Part 2: to be set when it
  is taken up.
- **Evidence so far:** the four declarations compiled in a scratch file
  on 15 December 2026, with an interval as a pair of endpoints. Existence
  needs `[LE X] [IsOrderComplete X]` and no `sorry`; uniqueness needs
  `[OrderedField R]` and rests on three open lemmas. Nothing is in the
  project. Working notes, [Q360 and Q361](Aim/Topology/Topology/NOTES.md).
- **Not decided:** the file; whether an interval is a pair or a
  structure carrying `left ≤ right`; the names; who writes the Lean; how
  the book's constructive reading (ε-trichotomy, uniform continuity
  only) is to sit in a classical project.
- **Dependencies:** part 1, none beyond
  [Completeness.lean](Aim/OrderTheory/Bounds/Completeness.lean) and the
  ordered-field lemmas. Part 2 needs the rational numbers (RAT-001,
  deferred) and `max` and `min` (ORD-003).
- **Relation to other items:** the form of completeness is a candidate
  entry for the list under TFAE-001; the construction is one of those
  named in the mathematical scope of `AGENTS.md` beside Dedekind cuts and
  Cauchy sequences.

## NORM-001 — Normed spaces: the norm, the induced metric, and `R2`

- **Status:** active (10 December 2026). Opened at the user's word ("add
  those to the Normed space todo"); the history of that day is under
  ANA-001.
- **Scope:** what is in `Aim/NormedSpaces` today: the structure `Norm X R`
  (written by the user) and `Norm.inducedMetric` in
  [Norm.lean](Aim/NormedSpaces/Norms/Norm.lean); the class `NormedSpace X R`
  and `NormedSpace.toNorm` in
  [NormedSpaces.lean](Aim/NormedSpaces/Spaces/NormedSpaces.lean); and
  `NormedSpaces.R2` in
  [NormedR2.lean](Aim/NormedSpaces/Spaces/NormedR2.lean). Banach spaces are
  not part of this item.
- **Completion condition:** the nine holes proved: the five metric axioms
  of `Norm.inducedMetric` (Ó Searcóid, Theorem 1.7.2) and the four norm
  axioms of `NormedSpaces.R2`.
- **Direction:** his own textbook form; deviation from Mathlib is allowed
  here and tidied up later (ANA-001, 10 December; notes Q122).
- **To check, by the user.** Each is a choice Claude made or left open on
  10 December. None is a commitment to change anything.
  1. **The norm on `R2`.** He named the space ("R2 will be our default
     one"), not the norm. Claude took the Euclidean norm,
     `Vector.euclideanNorm` (Ó Searcóid, Example 1.7.4). The cost: the file
     imports `Aim/Analysis/Euclidean` and the borrowed square root
     (BOR-001), and the triangle inequality needs Cauchy–Schwarz. The
     taxicab and maximum norms of
     [CoordinateDistances.lean](Aim/MetricSpaces/Metric/CoordinateDistances.lean)
     need neither.
  2. **A normed space as a metric space.** No instance gives
     `MetricSpace X R` from `NormedSpace X R`, and the class stores no
     metric. The metric is the value `NormedSpace.toNorm.inducedMetric`.
     The form that stores the metric is recommended (7 December), liked by
     him (10 December) and not written. A Banach space needs one of the
     two.
- **Needed by the five proofs and in no file.** Each was proved in a
  scratch file from the axioms of a vector space and of a group.
  1. `0 • v = 0`.
  2. `(-1) • v = -v`, from `add_smul`, `one_smul` and the first.
  3. `norm (-v) = norm v`, from the second, `norm_smul` and `abs (-1) = 1`.
     `dist_comm` uses it.
  Where they go is not decided: the first two are about every vector space
  and there is no file of theorems for `VectorSpace` yet.
- **Standing in the way.**
  - An abelian group has no `Sub`
    ([Group.lean](Aim/Algebra/Structures/Group.lean), "Not here"), so the
    induced distance is written `norm (x + -y)`.
  - `zero_le_one` in
    [Signs.lean](Aim/Algebra/Arithmetic/Multiplication/Signs.lean) is open, and
    the third lemma above rests on it.
- **Not checked.** The four axioms of `NormedSpaces.R2` were not proved in
  scratch.
- **Context:** notes Q117 to Q124 of
  [the working notes](Aim/Topology/Topology/NOTES.md);
  [spaces and Euclidean notes](architecture/spaces-and-euclidean-notes.md).

## ODE-001 — Linear ordinary differential equations for Coddington, chapters 2 and 3

- **Status:** deferred (scope given by the user on 7 December 2026, and
  recorded that day at the user's request: "Record it but we wont be doing
  this for awhile, a lot to work to").
- **Scope:** ordinary differential equations only, linear, "just enough for
  Coddington Chapter 2 and 3", "mostly computational". A declared linear
  differential equation of order `n`, a predicate saying that a function is
  a solution of it on a set, initial value problems, the characteristic
  polynomial, linear independence and the Wronskian for order 2, and the
  first-pass statements of the two chapters. Partial differential equations
  are outside the scope. So are, for the first pass, complex-valued
  solutions, repeated roots of order `n`, the annihilator method, the
  formulas with integrals, and power series (sections 3.7 to 3.9).
- **Design:** [linear ODE notes](architecture/linear-ode-notes.md). Apart
  from the scope, it is Claude's recommendation and the user has not
  confirmed it; its four open choices are not settled. Its sketch compiled
  as one scratch file against the project (Lean 4.32.1) with 12 statements
  left as `sorry`; nothing is proved and no Lean file was added. Coddington
  is not in the Librarian index, so the section list is from memory and has
  to be checked against the book.
- **Dependencies:** a derivative with its rules for sums, constant
  multiples and products; continuity on a set; a finite sum and
  natural-number powers; the exponential, sine and cosine, at least as
  interfaces. None of these exists:
  [Aim/Analysis/Derivative.lean](Aim/Analysis/Derivative.lean) and
  [Aim/Analysis/Limits.lean](Aim/Analysis/Limits.lean) have no declarations.
- **Completion condition:** the open choices are settled with the user, and
  the definitions and the first-pass statements of chapters 2 and 3 are in
  [Aim/DifferentialEquations/ODE](Aim/DifferentialEquations/ODE/ODEAggregator.lean),
  written by the user, and compile, with at least one worked example for
  each chapter. Learner proofs may remain explicit stubs; statement coverage
  must not be reported as proof completion.
- **Revisit trigger:** the derivative is defined in `Aim/Analysis` with the
  rules above and the user begins Coddington's chapter 1 or 2, or the user
  asks.
- **Relation to ANA-001:** this is the linear part of the ODE sequence
  listed there. It does not change that sequence or its order.

## CAT-001 — Category theory after Mac Lane, one concept at a time

- **Status:** deferred (paused by the user on 19 December 2026; started
  18 December 2026).
- **Requested by the user.** 18 December 2026: "Mac Lane is the book for
  CategoryTheory add it to the reading list." and "I'd like to learn a
  small concept per unit time so when I hit abstract algebra i am not
  lost." 19 December 2026, on pausing: "I want to pause this while I
  finish proving out things (and reading the mac lane stuff) I don't want
  to rush." and "Add a todo like other things and add the info."
- **Scope:** Saunders Mac Lane, *Categories for the Working
  Mathematician*, 2nd edition, read one small concept at a time, ahead of
  abstract algebra and beside the main line of work. He gives the notes;
  they are entered in the Google Doc "Category Theory Notes". He writes
  the Lean under `Aim/CategoryTheory/` and its proofs.
- **Done so far** (chapter I, §1, pp. 7–8):
  - [MetaCategory.lean](Aim/CategoryTheory/MetaCategory.lean), namespace
    `Aim.MetaCategory`: `Object`, `Arrow`, `Metagraph`, `Identity`,
    `Identities`, `Composition`, and the theorems `composition_assoc`,
    `composition_identity`, `identity_composition`, written and proved by
    him. Commit `23e8a77`.
  - The notes document, three parts: the metagraph; the metacategory; the
    axioms, with commutative diagrams.
  - 19 December 2026, at his request during the pause ("Add to the meta
    category section of the code and notes the formal "axioms" as Mac lane
    calls them ... I want to make sure they aer correct."): the three
    conditions of p. 7 that the book does not label are stated in
    `MetaCategory.lean` (`identity_source`, `identity_target`,
    `Composable`, `composition_source`, `composition_target`; four proofs
    open, his) and in the notes as Axioms 3.4 to 3.6; the notes have a
    part four with the axioms of a category in set theory (§2, p. 10).
    `CategoryTheory.lean` is still empty. Commit `c7f2696`; working notes
    Q555, Q556.
  - He closed the metacategory on 19 December 2026: "That effectively
    ends the meta-category and we transition to regular category theory."
- **Where it stands:** the table in the
  [reading guide](Aim/CategoryTheory/READINGS.MD#where-the-reading-stands).
  Next is the definition of a category (§2, p. 10), in a namespace apart
  from `Aim.MetaCategory`.
  [CategoryTheory.lean](Aim/CategoryTheory/CategoryTheory.lean) is empty
  and waits for it. Nothing is written for it.
- **Decisions that are his and are open:**
  1. The form of the definition: arrows with `dom` and `cod` (§2), or a
     type of arrows for each pair of objects (§8, p. 27).
  2. Whether sets and maps become an example by way of the map level of
     [the relations and functions design](architecture/relations-functions-maps.md#level-3-maps)
     (SET-001, stages 5 and 6, not written). His words, 19 December 2026:
     "we will most likely use the in house function for the category
     theory stuff and leverage the map interface we were planning to
     build." This entry does not authorize starting that stage.
     Decided by him on 19 December 2026, asked how the sets O and A of
     §2, p. 10 are to be written in Lean ("Wait for maps"): the Lean for
     §2 is not written until the map interface exists. Then O and A are
     sets of the project and `dom`, `cod`, `id` and `∘` are maps between
     them. When to write the map interface is still his to say. Q557.
  3. The size of a concept and the unit of time, and whether the ladder
     of 24 rungs in the reading guide is the plan.
- **Completion condition:** to be set by him on resuming. The ladder in
  the reading guide is a proposal and is not agreed.
- **Revisit trigger:** he says he has finished the proofs and the reading
  he paused for, or he pastes the
  [continuation prompt](Aim/CategoryTheory/CONTINUE.md) into a new
  session. For the Lean of §2 in particular: the map level of SET-001
  (stages 5 and 6) is written.
- **Evidence (19 December 2026):**
  `lake build Aim.CategoryTheory.CategoryTheoryAggregator` succeeds with
  no warning; `python scripts/check_conventions.py` passes;
  `python scripts/proof_status.py` gives CategoryTheory 3 of 3 without a
  hole. Working notes Q536 to Q552. After the axioms were stated the same
  day: the build succeeds with four `sorry` warnings and `proof_status.py`
  gives CategoryTheory 3 of 7. Working notes Q555 to Q557.

## PROOF-001 — Ono, chapter 1: the systems HK and LK

- **Status:** active (20 December 2026).
- **Requested by the user (20 December 2026):** "My goal is to do through
  1.2 that gets HK and LK established. So lets focus on getting 1.1 defined
  and into Lean properly. We won't worry about what is in the future. just
  get HK and it's structure in and the ability to do the axamples an prove
  lemma 1.1".
- **Source:** Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer,
  2019), sections 1.1 and 1.2.
- **Scope:** section 1.1: formulas, the Hilbert-style system HK, truth
  values and tautologies, Example 1.1 and Lemma 1.1. Section 1.2: the
  sequent system LK. Sections 1.3 and 1.4, and the systems LK* and LJ, are
  outside this item; their two files are placeholders.
- **Completion condition (Claude's wording of the request; his to change):**
  HK and LK are declared, and the statements of sections 1.1 and 1.2 that
  are entered in Lean are proved by him.
- **Section 1.1, written 20 December 2026:**
  [Formula.lean](Aim/ProofTheory/Formula.lean),
  [Tautology.lean](Aim/ProofTheory/Tautology.lean),
  [HKAxiomSchemes.lean](Aim/ProofTheory/HKAxiomSchemes.lean) (the twelve
  schemes as functions, `HKAxiom`, `HKProvable`) and
  [HKTheorems.lean](Aim/ProofTheory/HKTheorems.lean): eleven learner stubs,
  Example 1.1 in eight statements and Lemma 1.1 in three. Each of the
  eleven was proved in a scratch file against these definitions before the
  stubs were written. Checks of the definitions are in
  [tests/ProofTheory.lean](tests/ProofTheory.lean).
- **Evidence:** `lake build`, `lake env lean tests/ProofTheory.lean` and
  `python scripts/check_conventions.py` pass.
  `python scripts/proof_status.py` counts ProofTheory at 0 of 11.
- **Not written from section 1.1:** subformulas, the length of a formula
  and formula occurrences (pp. 3–4), and the substitution rule (p. 5).
  Example 1.1 and Lemma 1.1 do not use them.
- **Choices made by Claude, not decided by the user:** variables numbered
  by `Nat`; `∼α` an abbreviation of `α ⟶ 0` and not a constructor, as
  section 1.1 reads it; truth values in `Bool`; the symbols `⟶`, `⋎`, `⋏`,
  `∼`; the names of schemes 4 to 11; the names of the eleven statements;
  `Formula` a new type, not the `SententialFormula` of
  [the logic design](architecture/logic-foundations.md), which has no `∨`
  or `∧`.
- **Open before section 1.2:** LK has rules for `¬` and no constant `0`.
  How negation is treated there is his to decide. Notes Q563 lists this
  and the other open choices for the sequent files.

## BOR-001 — Borrowed functions: the ledger

- **Status:** active (the user, 10 December 2026: "Lets make a folder
  Borrowed under Aim. And put them there. Right now square root, we will do
  exponentiation with the number system build out. I want to start calc
  refresher(and it will bring in a ton of them mostly trig) soon.").
- **Scope:** [Aim/Borrowed/](Aim/Borrowed/BorrowedAggregator.lean) holds
  every function the project uses before it can construct it. One file for
  each function; the top of the file says what is borrowed, what is built
  on it and what repays it. No `axiom`.
- **The ledger.**

  | Function | File | Borrowed as | Used by | Repaid by | Repaid |
  |---|---|---|---|---|---|
  | square root, `sqrtNonneg` | [SquareRoot.lean](Aim/Borrowed/SquareRoot.lean) | the open statement `exists_nonneg_square_root` | [Euclidean.lean](Aim/Analysis/Euclidean/Euclidean.lean) (`Vector.euclideanNorm`) | a proof from completeness | no |
  | power `x ^ n`, `leanNatPow` | [Power.lean](Aim/Borrowed/Power.lean) | Lean's `Nat` as the type of the exponent; no statement is open | [Calculus.lean](Aim/Analysis/Calculus/Calculus.lean) (imported; one `example`); [Secant.lean](Aim/Analysis/Calculus/SingleVariable/Secant/Secant.lean) (`x ^ 2` in two computations); [SecondDegreeEquation.lean](Aim/Algebra/SecondDegreeEquation.lean) (`secondDegree`) and the files of [ConicSections](Aim/Geometry/AnalyticGeometry/ConicSections/ConicSectionsAggregator.lean) (the squares in the equations) | exponentiation on the project's natural numbers, the power `x ^ n` with `n : N`, and a theorem that the two powers agree through the cast `↑` | no |

- **The second row (the user, 10 December 2026):** "would it be hard to
  borrow power notation? We could work it in N tomorrow and give it back
  quickly and replace with our own. NaturalNumbers/Exponentiation.", then
  "Yes, write it" to `Aim/Borrowed/Power.lean`. It holds `pow_zero`,
  `pow_succ` and `pow_two`, all proved. Not decided: how `^` on `N` is
  given (a fourth layer of the contract, or a definition by `recurse`),
  and whether a literal exponent stays on Lean's `Nat` after the row is
  repaid (notes Q142).
- **Toward repaying the second row (10 December 2026):** exponentiation
  on the project's natural numbers is written, as a layer of the contract
  with seven statements open (NAT-001). Still needed: those proofs, the
  power `x ^ n` of a field element with `n : N`, and the theorem that the
  two powers agree. On `N` itself that theorem, `a ^ (↑n : N) = a ^ n`,
  was proved in scratch and is in no file.
- **Expected, not started, and not to be started without the user's
  word:** the power of a field element with an exponent in `N`; the
  trigonometric functions, with the calculus refresher.
- **Not decided:** how a function that completeness does not give (the
  trigonometric functions, the exponential) is borrowed. The opinion given
  was a class holding the properties that fix the function, and an instance
  from Mathlib in `validation/mathlib` to show the class can be satisfied
  (notes Q111). The user has not chosen.
- **Completion condition:** every row of the ledger is marked repaid: the
  borrowed statement is proved, or the class has an instance built in the
  project.
- **Evidence for the first row (10 December 2026):** `lake build` succeeds
  (208 jobs); `python scripts/check_conventions.py` passes (231 files);
  `tests/CoordinateSpace.lean` and `tests/MetricFit.lean` compile.
- **Notes:** Q111, Q112 in
  [the working notes](Aim/Topology/Topology/NOTES.md).

## TOPO-001 — Rename the folder `Aim/Topology/Topology/`

- **Status:** deferred (the user, 7 December 2026: "We will rename Topology
  later add it to the todo").
- **Scope:** the folder
  [Aim/Topology/Topology/](Aim/Topology/Topology/TopologyAggregator.lean),
  which holds `Topology.lean` (`IsTopology` and the first topologies),
  `Examples.lean` and the working notes `NOTES.md`. Its sibling
  `TopologicalSpace/` became `TopologicalSpaces/` on 7 December 2026 to
  match `Aim/MetricSpaces`; this folder was left. The new name is not
  settled; `Topologies/` is the candidate that matches the two plurals.
- **What the rename touches:** the folder's aggregator, which has to be
  named after the folder and so shares a base name with
  [Aim/Topology/TopologyAggregator.lean](Aim/Topology/TopologyAggregator.lean)
  today; the imports `Aim.Topology.Topology.*` in
  [TopologicalSpace.lean](Aim/Topology/TopologicalSpaces/TopologicalSpace.lean),
  `Examples.lean` and the two aggregators; and the links in `README.md`,
  this file, the notes in the folder and
  [the design notes](architecture/spaces-and-euclidean-notes.md).
- **Completion condition:** the user has named the folder; the folder and
  its aggregator carry that name; no import or link uses the old path;
  `lake build Aim.Topology.TopologyAggregator Aim.MetricSpaces.MetricSpacesAggregator`
  succeeds and `python scripts/check_conventions.py` passes.
- **Revisit trigger:** the user asks for it.
- **Relation to ANA-001:** a naming matter only. It changes no declaration
  and no step of the order of work.

## TOPO-002 — Filters, and the words "eventually" and "frequently"

- **Status:** active (1 January 2027, the user: "For right now when we
  collide with them we will define like mathlib. It wont hurt to put a
  boiler plate definition in Filters under topology."). Nothing is
  defined. The user writes the Lean.
- **Scope:** a filter on a type, and "eventually" and "frequently" along a
  filter, each defined as Mathlib defines it and only when the work first
  meets it. The family of terms ("for sufficiently large n", "almost all",
  "almost everywhere", "almost surely") is in note Q686. None of those is
  agreed to be built.
- **Constraint (his, the same day):** he is wary of putting these terms in
  topology or measure theory "because of circular inheritance". So
  [Interface/Filter.lean](Aim/Topology/Filters/Interface/Filter.lean)
  imports only `Aim/SetTheory` files, and a consumer imports that file,
  never `TopologyAggregator`. (That this is enough to avoid a cycle is
  Claude's reading; the folder is his choice.)
- **State on 1 January 2027:** the folder
  [Aim/Topology/Filters/](Aim/Topology/Filters/FiltersAggregator.lean) with
  its aggregator and two placeholder files, the interface file above and
  [Theorems/Filter.lean](Aim/Topology/Filters/Theorems/Filter.lean). No
  declarations. The interface file lists Mathlib's definitions, read in the
  copy under `validation/mathlib`.
- **Completion condition:** to be set when the first definitions are
  written.
- **Context:** the working notes, Q686 and Q687.

## TAC-001 — Consider extending `trivial` to close `x ∈ Set.univ`

- **Status:** planned.
- **Scope:** Evaluate whether `trivial` should try
  [`Aim.Set.mem_univ`](Aim/SetTheory/Theorems/Membership.lean) when the lemma
  is in scope. This would let learners close the forward direction of
  [`biInter_empty`](Aim/SetTheory/Theorems/IndexSets.lean) after introducing
  the hypothesis, without relying on how any set model represents membership.
- **Completion condition:** Record the decision and rationale. If adopted,
  verify that `by trivial` closes `x ∈ Set.univ` for an arbitrary `[SetModel X]`
  and that the existing [tactic tests](tests/Tactics.lean) still pass.
  Keep [AimTactic.lean](Aim/Common/AimTactic.lean) independent of Set Theory imports.

## TAC-002 — Apply De Morgan's laws by name

- **Status:** done.
- **Completion condition:** `DeMorgan` applies logical and set laws at the
  goal, at named hypotheses or at `*`. A difference over a union uses a
  matching nonemptiness hypothesis or leaves the premise as a goal.
- **Evidence:** [DeMorgan.lean](Aim/Common/DeMorgan.lean) resolves names in
  the [central registry](Aim/Common/DeMorganRules.lean) at the point of use,
  excluding the declaration being proved. Mathematical files need no rule
  attributes. The [logic](tests/Tactics.lean) and
  [set](tests/DeMorgan.lean) examples compile, including bounded families
  and collections with arbitrary set models.

## VAL-001 — Keep the validation package on a current Mathlib

- **Status:** planned (raised by the user on 6 December 2026: "we should
  track Mathlib and keep the version up to date. But it will drive some
  rework"). Nothing is changed yet.
- **State on 6 December 2026:** [lean-toolchain](lean-toolchain) and
  [validation/mathlib/lean-toolchain](validation/mathlib/lean-toolchain)
  are both `v4.32.1`, and
  [validation/mathlib/lakefile.lean](validation/mathlib/lakefile.lean)
  pins Mathlib at the tag `v4.32.1` (commit of 23 July 2026). The newest
  stable Mathlib tag is `v4.36.0`. The validation package requires the
  root package, so the two share one Lean version: moving Mathlib moves
  the Lean toolchain of the whole project.
  [lean-build.yml](.github/workflows/lean-build.yml) did not build the
  validation package, which is how the `expandLemma` clash (NAT-001,
  progress of 6 December) went unseen. **Added the same day, on the
  user's instruction:** a job `validation` in that workflow, which builds
  `validation/mathlib` with `leanprover/lean-action` and Mathlib's
  prebuilt files, and `validation/**` in the workflow's paths. Evidence:
  the job passed on its first run on GitHub, for commit `db45d28`, in
  2 minutes 27 seconds.
- **Where rework comes from:** a new Lean version can change the core
  lemmas the certificates cite and the Lean internals used in
  [Tactics.lean](Aim/Common/Tactics.lean); a Mathlib rename breaks only a
  comparison in the validation package; a rename in `Aim/` to follow
  Mathlib is a choice. **Added on 7 December 2026:** `push_neg` and the
  `@[push]` attribute, copied from the Mathlib tag `v4.32.1`, use Lean's
  simplifier internals (`Simp.rewrite?`, `Simp.main`, `DiscrTree`), so
  that file now depends on more of Lean than before. At that tag Mathlib
  itself warns that `push_neg` is deprecated in favour of `push Not`; the
  copy keeps the one spelling `push_neg`. `not_le` and `not_lt` are tagged
  in [TotalOrder.lean](Aim/OrderTheory/Orders/TotalOrder.lean); checks are in
  [tests/Tactics.lean](tests/Tactics.lean) and
  [tests/Algebra.lean](tests/Algebra.lean).
- **Open decisions (the user's):** how often to update; whether a name in
  `Aim/` follows Mathlib when the two differ. (Whether CI builds the
  validation package was decided on 6 December 2026: it does.) First case: `add_le_add_right` and `IsAddLEAddRight`
  (15 occurrences in four files under `Aim/`) have the statement Mathlib
  now calls `add_le_add_left`. In
  [conventions.json](Aim/Common/conventions.json) the rule for
  `_left, _right` ("the side that varies") gives Mathlib's name, and the
  example `le_of_add_le_add_right` in the same file gives the present one.
- **Completion condition:** the open decisions are recorded; the
  toolchain and Mathlib are at the agreed version; `lake build` passes at
  the root and in `validation/mathlib`, with every file under `tests/`
  and `python scripts/check_conventions.py`; and each name that differs
  from Mathlib's is either changed or listed in the validation file.

## REF-001 — Separate mathematical reference sheets

- **Status:** done (6 December 2026).
- **Scope:** Set Theory, Order Theory, and a calculus-style Table of Integrals,
  modeled on the existing Ordered Field Axioms reference.
- **Completion condition:** three separate PDFs, with retained LaTeX sources
  in `notes/references/`, compiled and visually inspected.
- **Evidence:** [reference index and build commands](notes/references/README.md).
  Set Theory and Order Theory each have two pages; the integral table has
  four. These are statement references, not completed Lean proofs or new
  formalization. No learner proof holes were changed.

## NOTES-001 — Multi-volume TeX notes framework

- **Status:** done (7 December 2026).
- **Scope:** replace the old source-note setup with a locally owned LRA TeX
  framework in `notes/common/`, portraits in `notes/images/`, and independent
  volume and book roots. Volume I, Book I is **The Natural Numbers**, reserved
  for William's natural-number constructions; its body starts empty.
- **Completion condition:** the empty volume and book roots compile, rendered
  pages are inspected, and the shared layout and build commands are documented.
- **Evidence:** all six roots compile with LuaLaTeX/latexmk; all 16 rendered
  pages were inspected, including the volume contents links and book dividers.
- **Superseded by NOTES-002.** The [series framework](notes/README.md)
  remains. The natural-number constructions now belong in
  [Book 4](notes/volume-i/construction-of-the-number-systems/index.tex).
- **Boundary:** reference sheets and the Lean operator-precedence note are
  retained. No mathematical content or learner proofs are added.

## NOTES-002 — Volume 1, Foundations

- **Status:** done.
- **Completion condition:** the virtual volume lists four independent books
  in the agreed order, each with a separately buildable *Associated Theorems*
  companion. Reuse portraits and the Cantor page. Leave the chapter lists
  empty and document how Lean dependencies guide placement.
- **Evidence:** [eight roots and chapter lists](notes/README.md),
  [volume front matter](notes/volume-i/foundations.tex) and
  [shared cover](notes/common/book-preamble.tex). All eight documents built
  with LuaLaTeX and latexmk. All 16 pages were rendered and inspected.
  The old combined roots and placeholder books have been retired.
- **Book setup follow-up:** Each pair shares an empty `references.bib`.
  All eight documents have a contents page. Book 2 now has a heading for
  [Chapter 1](notes/volume-i/set-theory/chapter-01/index.tex) and
  [reading notes and an axiom chapter plan](notes/volume-i/set-theory/NOTES.md).
  All eight rebuilt, all 25 pages were inspected, and the contents link to
  Chapter 1 was checked.
- **Chapter layout:** the [book index](notes/volume-i/set-theory/index.tex)
  now inputs [Preliminaries](notes/volume-i/set-theory/chapter-01/index.tex)
  and [Axiom of Extensionality](notes/volume-i/set-theory/chapter-02/index.tex).
  Each chapter index orders its files. [Mathematical Sets](notes/volume-i/set-theory/chapter-01/sets.tex)
  introduces opaque sets, membership, the origins of ZFC and set-builder
  notation in Chapter 1.
  The eight nested book and companion roots built with MiKTeX. Both chapter
  links work in the contents.
- **Book 2, Chapter 2:** The [chapter index](notes/volume-i/set-theory/chapter-02/index.tex)
  orders the [axiom](notes/volume-i/set-theory/chapter-02/axiom.tex),
  [membership diagram](notes/volume-i/set-theory/chapter-02/figure-extensionality.tex),
  [laws of equality](notes/volume-i/set-theory/chapter-02/equality.tex),
  [inclusion and antisymmetry](notes/volume-i/set-theory/chapter-02/consequences.tex)
  and [uniqueness](notes/volume-i/set-theory/chapter-02/uniqueness.tex).
  The [companion](notes/volume-i/set-theory/associated-theorems/chapter-02/index.tex)
  groups the two witness criteria. The [chapter plan](notes/volume-i/set-theory/NOTES.md#chapter-2-theorem-plan)
  links the corresponding Lean statements, whose new proofs remain open.
  The [shared environments](notes/common/environments.tex) use AMS definition
  style for examples (bold heading) and remark style for remarks (italic heading).
  Book 2 rebuilt and the contents and cross-references were checked.
- **Book 2 reference pages:** The [notation list and glossary](notes/README.md#notation-and-glossary)
  collect entries recorded in the chapters and link back to their first use.
  The [book root](notes/volume-i/set-theory/index.tex) prints both at the end.

## NOTES-003 — Build Foundations books in Docker

- **Status:** done locally. The hosted workflow has not been run.
- **Completion condition:** a single documented command builds all four
  books and their companions with an updated, pinned TeX Live image.
  Generated files stay out of Git. A read-only workflow runs the same
  command and collects the PDFs.
- **Evidence:** [build instructions](notes/README.md#docker-build),
  [Compose service](notes/compose.yaml), [build script](notes/docker/build.sh),
  [workflow](.github/workflows/build-notes.yml) and [ignore rules](.gitignore).
  TeX Live 2026 with latexmk 4.90 produced eight PDFs. All 26 pages were
  inspected. Their text matched MiKTeX after expanding the fi ligature.
  Checks for missing roots, contents links and ignored outputs passed.

## Existing subject plans

- [Logic layout and checklist](Aim/Logic/logic-todo.md).
- [Set theory reading and proof sequence](Aim/SetTheory/READINGS.MD).
- [Relations reading guide and proof sequence](Aim/Relations/READINGS.MD).
- [Order theory readings and deferred lattice/completeness work](Aim/OrderTheory/READINGS.MD).
- [Real analysis through curves, surfaces and manifolds](architecture/analysis-through-curves.md) (ANA-001).
- [Category theory reading guide, state and continuation prompt](Aim/CategoryTheory/READINGS.MD)
  (CAT-001).
- [Natural-number architecture and deferred laws](architecture/natural-numbers.md).
- [Algebra statement worklist](Aim/Algebra/OrderedField_Lemmas.md).
- [Algebraic identities](Aim/Algebra/READINGS.MD) and
  [number theory](Aim/NumberTheory/READINGS.MD) after Gray (GRAY-001).
- [Linear ODE scope and design, deferred](architecture/linear-ode-notes.md).
- [Algebra moves, operation certificates and a small reorganization](architecture/algebra-moves-and-certificates.md)
  (recorded 8 December 2026; a discussion snapshot the user expects to change
  considerably, with no backlog item and no authorization to implement). It
  reads [the arithmetic structure ladder](architecture/arithmetic-structure-ladder.md),
  pushed from a web session the same day, against the repository.
- [The order to do the open proofs in](architecture/proof-order.md) (recorded
  16 December 2026 on the user's instruction, "Save it", and made again on
  17 December 2026; a snapshot of 569 open declarations in 55 files, with
  no backlog item and no authorization to prove or to move a lemma). Each
  open declaration is named, in order, in
  [the listing](architecture/proof-order-listing.md).
- [Proof log](notes/proof-log/README.md) (started 16 December 2026 on the
  user's instruction: the rigorous English proof of each open theorem,
  written before its Lean, in the order of the file above. Entry 1 is
  [`recursion`](notes/proof-log/recursion.md), Feferman's Theorem 3.4; its
  Lean proof is open, and IND-001 is unchanged).
- [Project map and deferred real-number constructions](README.md).

## STYLE-001 — Bullet comments and hypothesis names in the proofs under `Aim/`

- **Status:** active (reopened 21 December 2026; the first pass was done on
  13 December 2026).
- **Second pass, requested by the user (21 December 2026):** "Please start a
  process to correct the variable names in my proofs. do indexedsets.lean
  first". Names only; bullet comments were not asked for this time.
  - **Process, one file at a time:** `python scripts/proof_names.py` gives the
    worklist, and with a file name, each place. Rename by the convention
    of this pass. Then `python scripts/proof_names.py --compare OLD NEW` has to
    report that only names differ, and `lake build` has to pass.
  - **Convention of this pass:** the user on the shorthand names (`hxFi`,
    `himp`, `hall`): "I wanted something more semantically meaningful". So a
    name reads as the fact, in the words of Lean's lemma names: `x_mem_S`,
    `S_subset_T`, `each_Fi_subset_T`, `x_mem_T_of_mem_union` (conclusion,
    `of`, hypothesis). Each new fact gets a new name. Confirmed by the
    user ("Yes, do Indexed.lean", 21 December 2026), with the shorthand of 13
    December (`hxS`, `hab`) replaced too in each file as it is reached.
    A set introduced in a proof is an uppercase letter and an index is `i`
    or `j`. Hypotheses named in a statement (`hS`, `hFG`) keep their names,
    since callers can use them.
  - **Done:** [IndexSets.lean](Aim/SetTheory/Theorems/IndexSets.lean),
    [Indexed.lean](Aim/SetTheory/Theorems/Indexed.lean).
  - **Completion condition of this pass:** each place on the worklist is
    renamed or was looked at and kept.
- **Requested by the user (13 December 2026):** "go through the code in Aim/
  and fix the comments on the `. -- ` and put a succinct english comment
  there. I also want you to tidy up the variable names. I use a lot of gg qq".
- **Scope:** in the proofs under `Aim/`, every case bullet that had an empty
  comment, or a one-word one (`->`, `<-`, `mp`, `mpr`, `pos`, `neg`, `lhs`,
  `rhs`), now carries a short English comment; placeholder hypothesis names
  (`gg`, `qq`, `hh`, `kk`, `ff`, `jjj`, `mm`, `ss`, `tt`, `xx`, `h1`, `h2`,
  `h'` and the like) are renamed for what they say. Nothing else changed.
- **Conventions used.** `(⇒)` and `(⇐)` for the two directions of an "if and
  only if"; `case …` for a case split; `base:` and `step:` in an induction;
  otherwise the statement the bullet proves. Names: `hxS` for `x ∈ S`, `hxnS`
  for `x ∉ S`, `hab` for `a ≤ b`, `hlt`, `heq`, `hgt` for the three
  comparisons, `hboth` for an "and", `himp` for an implication, `heq` for an
  equation being rewritten step by step. A set is an uppercase letter and an
  element lowercase, so a set that had been introduced as `x`, `sX` or `hS`
  is now `A` or `S`.
- **Completion condition:** no empty or one-word bullet comment and no
  placeholder name is left under `Aim/`; no statement, proof step or line
  count has changed; the project builds.
- **Evidence:** 42 files, 1242 lines changed, the same number added as
  removed in every file (so line numbers recorded elsewhere, for example in
  SET-005, still hold); no changed line is a declaration; a scan finds no
  remaining empty bullet or placeholder name; `lake build` completes
  (228 jobs); every file under `tests/` compiles with no error;
  `python scripts/check_conventions.py` passes; `python scripts/proof_status.py`
  gives the same 587 of 939 as before.
- **Not done:** a lone `h` was left where it is the only hypothesis in the
  proof; names that already said something (`hadd1`, `hreplace`, `hContra`)
  were kept; proof steps were not shortened or restructured. Two bullets
  inside proofs that are still holes got a comment from the statement only:
  [Predicates.lean](Aim/SetTheory/Theorems/Predicates.lean) and
  [MetricSpaces.lean](Aim/MetricSpaces/Spaces/MetricSpaces.lean).

## CHAL-001 — Challenge every theorem: a retrospective, then a rubric

- **Status:** active (started 27 December 2026 with set theory).
- **Progress:** stage 1 for set theory is written:
  [retrospective](notes/retrospective/set-theory.md). It has thirteen
  main entries: ten proposed by Claude, and three on subjects the user added
  (covers, monotonicity, and how membership and inclusion interact). No other
  subject is started.
- **Requested by the user (27 December 2026):** "Add to the todo list. We
  will start this with a retrospective of the lean repo and ensure notes and
  theorem analysis are are all caught up and develop a theorem challenging
  rubric".
- **The habit it serves:** for each abstract theorem, write down which
  theorem about ℝ it generalizes, and one example where it fails when a
  hypothesis is dropped.
- **Stage 1, the retrospective:** go through the Lean files under `Aim/` and
  list, subject by subject, what is proved, what is open, and which main
  theorems have no notes or no analysis. "Analysis" is read here as the two items of
  the habit; the user has not defined it.
- **Stage 2, catching up:** fill the gaps in the notes and the analysis that
  stage 1 lists.
- **Stage 3, the rubric:** a short fixed list of questions to put to any
  theorem, tried on a few theorems before it is used on the other main ones.
  Candidate questions (Claude's proposal, to be confirmed):
  1. What does it say in one English sentence?
  2. Which theorem about ℝ, or which concrete case, does it generalize?
  3. Where does the proof use each hypothesis?
  4. For each hypothesis, what example breaks the theorem without it? If
     there is none, can the hypothesis go?
  5. Is the converse true? If the theorem is an inclusion or a one-way
     implication, what example shows it is not an equality or an "if and
     only if"?
  6. What is the least structure on which it still holds?
- **Completion condition (proposed by Claude, to be confirmed):** the
  retrospective is written, every gap it lists is filled or deferred with a
  reason, and the rubric is agreed and has been applied to at least one
  main theorem in each subject that has proved theorems.
- **Decided by the user (27 December 2026): "Main ones only".** Only the
  main theorems get the analysis; membership lemmas get none. On that day
  `python scripts/proof_status.py` counted 1,014 of 1,923 proved. Stage 1
  proposes which theorems are the main ones in each subject, for him to
  confirm. His rule, the same day: "think like a book the main ones are the
  ones that are important to dissect. not every little one."
- **Not decided:**
  - what takes the place of question 2 for sets, relations and orders,
    where there is often no theorem about ℝ behind the statement;
  - where the analysis is kept: the working notes, the
    [proof log](notes/proof-log/README.md), or a file of its own;
  - whether counterexamples are also written in Lean. If they are, they are
    learner exercises unless he asks otherwise.
- **Context:** [working notes](Aim/Topology/Topology/NOTES.md), Q636 and
  Q637; [proof order](architecture/proof-order.md);
  [arithmetic structure ladder](architecture/arithmetic-structure-ladder.md),
  which already sorts the laws of arithmetic by the structure they need.

## TRACK-001 — Lightweight TODO policy and proof reporting

- **Status:** done (28 November 2026).
- **Completion condition:** document creation/review rules, provide a root index,
  and supply a reusable source-count command with explicit verification limits.
- **Evidence:** [AGENTS.md](AGENTS.md#todo-creation-and-review), this index,
  and [proof_status.py](scripts/proof_status.py).
- **Added (9 December 2026), on the user's instruction ("Yes, write it"):**
  [sorry_audit.py](scripts/sorry_audit.py) with
  [SorryAudit.lean](scripts/SorryAudit.lean), a report from the compiled
  project of the theorems and instances that have no `sorry` of their own and
  rest on a declaration that has one. It is the dependency audit that
  `proof_status.py` says it does not do. It is a report: it is not in CI and
  changes no rule in `AGENTS.md`. Checked that day: its 352 declarations with
  a `sorry` are the 352 `sorry` warnings of `lake build`; for all 1233
  declarations it lists, "has or rests on a `sorry`" agrees with Lean's
  `collectAxioms` (380 of them); a probe module with a `sorry` in a proof, a
  value, a statement, an instance field and a private theorem was classified
  correctly. On that day: 769 theorems and instances, 348 with a `sorry` of
  their own, 22 resting on one, 399 resting on none; no `sorry` in a value or
  a statement.
- **Review trigger:** if startup backlog review wastes context or slows work,
  revisit the provisional rule with the user. No background monitoring is enabled.

## SITE-001 — Proof atlas on the project site

- **Status:** done (16 December 2026).
- **Added on the user's instruction** ("Port it to Aim", "add it to the site we
  have", "Publish it"): the corpus wheel of `lra-lean`, ported.
- **Completion condition:** the page is public at
  `https://wsollers.dev/AdventuresInMath/proof-map/` and is linked from the
  mathematics landing page there.
- **Evidence:** [the page](site/proof-map/index.html) with its script and
  stylesheet; [proof_map.py](scripts/proof_map.py) with
  [ProofMap.lean](scripts/ProofMap.lean), which write
  `site/proof-map/data.json` from the compiled project; a card on
  [site/index.html](site/index.html); a section in [README.md](README.md#proof-atlas).
  Checked that day against a successful `lake build`: 2,147 declarations, 672
  with a `sorry` of their own, the same 672 that `sorry_audit.py` reports; the
  page was opened from a local server in both layouts.
  Published that day: commit `6dc6479` here and commit `8091424` of
  `wsollers/wsollers.github.io`, whose deploy step copies `site/proof-map/`
  and whose landing page links to it. The deploy run succeeded, and the live
  page loaded the 2,147 declarations with no error.
- **Regeneration (16 December 2026, on the user's "Add the workflow"):**
  [proof-atlas.yml](.github/workflows/proof-atlas.yml) builds the project
  after a push to `main` that changes a Lean file, writes the data again, and
  commits the file when it has changed, as the ordered-field PDF workflow
  does. Pushed that day as commit `10010c3`. Its first run succeeded and
  committed the data as `7acb143` (2,171 declarations, 645 with an open
  proof).
