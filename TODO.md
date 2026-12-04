# Project backlog

This is the index of agreed work beyond existing theorem exercises. Detailed
plans remain in their subject files; proof holes remain in Lean. Policy lives
in [AGENTS.md](AGENTS.md#todo-creation-and-review).

Statuses: **planned** (agreed, not started), **active** (under way),
**deferred** (wait for the stated trigger), **done** (completion condition met).
Listing an item does not authorize work on it in an unrelated task.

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
- **Coverage report:** `python scripts/check_builtins.py` (added 3 December
  2026) builds the project and lists the Lean built-ins its files write that no
  card shows. On 3 December 2026 it listed 58 core declarations and 8 tactics.
  The list is a report; it is not part of the completion condition.
- **Publication:** automatic approval review rejected the Sites network retry,
  requesting explicit approval to publish this payload. The live app is unchanged.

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

## SET-001 — General relations and functions interfaces

- **Status:** active (started 1 December 2026 with the type of relations).
- **Scope:** introduce sibling `Aim/Relations` and `Aim/Functions` developments
  when their first definitions are needed, including composition and identities;
  follow with function images, preimages, and their set laws.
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
  changed: `Aim/Functions` defines only `graph` so far.
  `epigraph` and `hypograph` were added to the design's vocabulary the same
  day; they are not written and wait for convexity.
- **Context:** [set reading and development sequence](Aim/SetTheory/READINGS.MD)
  and [relations reading guide](Aim/Relations/READINGS.MD) (Feferman,
  Enderton, Jech, Tarski, Givant; written 1 December 2026; Suppes,
  *Axiomatic Set Theory*, added the same day, not in the library and not
  page-checked).
- **Progress (1 December 2026):** the folder `Aim/Relations` exists with
  [Interface/Relation.lean](Aim/Relations/Interface/Relation.lean) and its
  [aggregator](Aim/Relations/RelationsAggregator.lean). No contract class
  and no `Constructions` folder: a relation is a set of pairs, so the set
  contract already covers it. Written so far, following Feferman §2.3: the
  product of two sets `×ˢ`
  ([Interface/Product.lean](Aim/SetTheory/Interface/Product.lean), stage 0
  of the design), and the type `Relation` with `domain` and `range` (the
  start of stage 1). Their six statements are learner stubs in
  [Theorems/Product.lean](Aim/SetTheory/Theorems/Product.lean) and
  [Theorems/Relation.lean](Aim/Relations/Theorems/Relation.lean); each was
  proved in a scratch file, so each is provable as stated. By 3 December
  2026 the learner had proved all six (no `sorry` in either file; `lake
  build` passes), and the monotonicity statement was renamed from
  `prod_subset_prod` to `prod_mono`. Examples are in
  [tests/Relations.lean](tests/Relations.lean). Also written: the pair
  `{a, b}` in [Interface/Pair.lean](Aim/SetTheory/Interface/Pair.lean),
  with three learner stubs in
  [Theorems/Pair.lean](Aim/SetTheory/Theorems/Pair.lean); and the ordered
  pair contract
  ([Interface/OrderedPairInterface.lean](Aim/SetTheory/Interface/OrderedPairInterface.lean))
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
  ([Interface/FunctionGraph.lean](Aim/Relations/Interface/FunctionGraph.lean)),
  and `Aim/Functions` now exists with `graph`
  ([Interface/Function.lean](Aim/Functions/Interface/Function.lean)), six
  learner stubs ([Theorems/Graph.lean](Aim/Functions/Theorems/Graph.lean))
  and its [aggregator](Aim/Functions/FunctionsAggregator.lean). Not
  written: the converse, `Injective`, `SurjectiveOn`, `TotalOn`, the
  duality theorems, `IsFunctionGraph`, the other views of a function, and
  every later stage.
- **Progress (3 December 2026):** the user limited this pass to what the
  natural numbers use. Written: `Relation.converse`
  ([Interface/Relation.lean](Aim/Relations/Interface/Relation.lean)) and
  `Relation.TotalOn`
  ([Interface/FunctionGraph.lean](Aim/Relations/Interface/FunctionGraph.lean)),
  with four learner stubs: `mem_converse_iff` and `converse_converse` in
  [Theorems/Relation.lean](Aim/Relations/Theorems/Relation.lean), and
  `totalOn_iff_subset_domain` and `totalOn_univ_iff` in the new
  [Theorems/FunctionGraph.lean](Aim/Relations/Theorems/FunctionGraph.lean).
  All four were proved in a scratch file. `lake build` passes. The
  deviation `R⁻¹` → `R.converse` is in `Aim/Common/conventions.json`.
  Still not written: image, preimage, composition, identity, restrictions,
  `Injective`, `SurjectiveOn`, the duality theorems, `IsFunctionGraph`,
  the other views of a function, and every later stage. The six stubs in
  `Aim/Functions/Theorems/Graph.lean` are still open.

## SET-002 — ZFC and NBG constructions with certificates

- **Status:** deferred.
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
- **Scaffold (29 November 2026):** the folder and its two files exist and are
  imported by the aggregator, with no declarations:
  [ZFCSet.lean](Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean) and
  [Satisfies/SetInterface.lean](Aim/SetTheory/Constructions/ZFCSet/Satisfies/SetInterface.lean).
  This does not start the development; the status stays deferred. NBG has no
  folder.

## SET-003 — Certificate that `Aim.Set` agrees with Mathlib's `Set`

- **Status:** planned.
- **Scope:** in the separate `validation/mathlib` package only, show that the
  map between `Aim.Set` and Mathlib's `Set` preserves membership, inclusion,
  union, intersection, difference, complement, and the indexed and collection
  unions and intersections.
- **Completion condition:** those statements are proved and the validation
  package builds.
- **Files:** [validation set comparison](validation/mathlib/AimMathlibValidation/Set.lean),
  which today proves the two round trips only.

## CARD-001 — Finite sets, equinumerosity, counting and countable sets

- **Status:** planned (design written 30 November 2026; its five open
  decisions are not settled, and implementation needs explicit
  authorization).
- **Scope:** four layers. Finite and infinite sets, defined from sets alone.
  Equinumerosity and domination, with Cantor's theorem and
  Schröder–Bernstein. Counting with natural numbers and the pigeonhole
  principle. Countable and uncountable sets. Cardinal numbers as objects are
  outside the scope.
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
  complete ordered field.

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
  [FunctionGraph.lean](Aim/Relations/Interface/FunctionGraph.lean), `graph`
  in [Function.lean](Aim/Functions/Interface/Function.lean), and six learner
  stubs in [Graph.lean](Aim/Functions/Theorems/Graph.lean) (`mem_graph_iff`,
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
  proved).
  **Direction since 3 December 2026: formalize Landau, *Foundations of
  Analysis*, Chapter I, as closely as possible, at base 0.**
- **Scope:** eleven stages, numbered 0 to 9 with 1b. The Peano system shown
  to be sound (it exists, its axioms are independent). Induction and the
  successor. Order and well order from the successor, with strong induction
  (stage 1b). The iteration theorem with the data and the function named by
  one predicate. The isomorphism of Peano systems and recursion whose step
  sees the index. The operation laws and bundles that arithmetic needs. The
  zero-based and one-based markers. Additive arithmetic and its bridge to
  the order. Landau's own system as a certificate. Multiplication.
  Exponentiation (stage 9)
  is deferred again. The order of work is the Landau track of the third
  design change below, not the stage numbers.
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
  `Relation.converse`, and stage 2 on a carrier set needs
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
  needs neither [Graph.lean](Aim/Functions/Theorems/Graph.lean), the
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
- **Consumers:** CARD-001 layers 2 and 3, ANA-001, the cast and the Archimedean
  property in [Archimedean.lean](Aim/Algebra/Archimedean.lean), and the
  construction of the integers.
- **Readings:** [number systems](Aim/NumberSystems/READINGS.MD).

## ANA-001 — Analysis on the real line: sequences and the metric topology of ℝ

- **Status:** deferred (agreed with the user on 3 December 2026; no design
  written).
- **Scope:** analysis proper, started once the natural numbers are built and
  proved. Sequences as functions from the natural numbers. The real line,
  over the complete-ordered-field interface. Euclidean `n`-space, starting
  with `ℝ¹`. The metric topology of the real line, limited to what a first
  course in analysis uses and with nothing deeply topological. It is not
  built all at once.
- **Completion condition:** to be set when the design is written. The
  first step is a design that names the definitions and theorems of the
  first unit (sequences and convergence on the real line) and their
  sources.
- **Revisit trigger:** the Landau track of NAT-001 (steps L0 to L4) is
  proved, so that sequences have a proved index set.
- **Dependencies:** NAT-001 for the natural numbers and their order; the
  [field bundles](Aim/Algebra/Structures/Field.lean) for
  `CompleteOrderedField`, whose lemmas are partly open;
  [order completeness](Aim/OrderTheory/Completeness.lean) and
  [intervals](Aim/OrderTheory/Intervals.lean). Per AGENTS.md, analysis is
  developed over the abstract interface; a construction of the real
  numbers instantiates it later.
- **Files today:** stubs with a docstring and no declarations in
  [Aim/Analysis](Aim/Analysis/AnalysisAggregator.lean) (sequences, series,
  limits, derivative, integral) and
  [Aim/Topology](Aim/Topology/TopologyAggregator.lean);
  [MetricSpace.lean](Aim/Topology/MetricSpace.lean) has one structure,
  `Distance`.

## Existing subject plans

- [Logic layout and checklist](Aim/Logic/logic-todo.md).
- [Set theory reading and proof sequence](Aim/SetTheory/READINGS.MD).
- [Relations reading guide and proof sequence](Aim/Relations/READINGS.MD).
- [Order theory readings and deferred lattice/completeness work](Aim/OrderTheory/READINGS.MD).
- [Natural-number architecture and deferred laws](architecture/natural-numbers.md).
- [Algebra statement worklist](Aim/Algebra/OrderedField_Lemmas.md).
- [Project map and deferred real-number constructions](README.md).

## TRACK-001 — Lightweight TODO policy and proof reporting

- **Status:** done (28 November 2026).
- **Completion condition:** document creation/review rules, provide a root index,
  and supply a reusable source-count command with explicit verification limits.
- **Evidence:** [AGENTS.md](AGENTS.md#todo-creation-and-review), this index,
  and [proof_status.py](scripts/proof_status.py).
- **Review trigger:** if startup backlog review wastes context or slows work,
  revisit the provisional rule with the user. No background monitoring is enabled.
