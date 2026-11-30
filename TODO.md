# Project backlog

This is the index of agreed work beyond existing theorem exercises. Detailed
plans remain in their subject files; proof holes remain in Lean. Policy lives
in [AGENTS.md](AGENTS.md#todo-creation-and-review).

Statuses: **planned** (agreed, not started), **active** (under way),
**deferred** (wait for the stated trigger), **done** (completion condition met).
Listing an item does not authorize work on it in an unrelated task.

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

- **Status:** planned.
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
- **Context:** [set reading and development sequence](Aim/SetTheory/READINGS.MD).
  Work follows the current set foundations when the user resumes this stage.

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

## Existing subject plans

- [Logic layout and checklist](Aim/Logic/logic-todo.md).
- [Set theory reading and proof sequence](Aim/SetTheory/READINGS.MD).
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
