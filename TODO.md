# Project backlog

This is the index of agreed work beyond existing theorem exercises. Detailed
plans remain in their subject files; proof holes remain in Lean. Policy lives
in [AGENTS.md](AGENTS.md#todo-creation-and-review).

Statuses: **planned** (agreed, not started), **active** (under way),
**deferred** (wait for the stated trigger), **done** (completion condition met).
Listing an item does not authorize work on it in an unrelated task.

## LOGIC-001 — Logical interface and Lean construction certificate

- **Status:** deferred.
- **Scope:** define a small project-owned interface for the logical laws needed
  by mathematics; supply Lean's propositions and connectives as a construction
  and prove its satisfaction certificate. Separate constructive and classical
  laws. Preserve ordinary Lean notation and proof tactics for the concrete use.
- **Completion condition:** interface, construction, and certificate compile;
  dependencies and classical assumptions are documented. This is not a proof
  of Lean's consistency or the soundness of a future object-language calculus.
- **Revisit trigger:** explicit authorization to implement after the design
  discussion in LOGIC-002. Planning has begun separately; implementation remains
  deferred. It does not block Complement or Indexed proofs.
- **Context:** [identity/equality architecture](architecture/identity-and-equality.md),
  [metalanguage boundary](Aim/MetaLanguage/MetaLanguageAggregator.lean), and
  [object-language logic plan](Aim/Logic/logic-todo.md). The existing logic plan
  is separate from this interface task.

## LOGIC-002 — Plan logic foundations and validity queries

- **Status:** active (design only; 28 November 2026).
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
