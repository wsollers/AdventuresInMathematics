# Logic: layout and to-do

One folder per logic. Each logic owns the same three things, added only when
the reading reaches them:

| File | Contents |
|---|---|
| `Syntax.lean` | symbols, formulas, the induction principle for formulas |
| `Semantics.lean` | what a model is, and when a formula is true in it (`⊨`) |
| `Proof.lean` | one deductive calculus (`⊢`) |

Soundness and completeness go in a fourth file, `Meta.lean`, when there is
something to state. Do not create a file before it has a first definition.

The architecture is in
[logic-foundations.md](../../architecture/logic-foundations.md) (LOGIC-001):
what the logics share, how each one extends the last, and the stage order.
Where this checklist differs from it, the architecture governs. In particular
it settles the open decision below in favour of Lean's `Nat` with arguments as
`MetaTuple (Term L) k` (that is, `Fin k → Term L`), and it lists exactly which
set files logic may reach through `MetaSet`.

## What logic may depend on

- Lean's kernel logic and inductive types (the metalanguage; see
  `Aim/MetaLanguage/MetaLanguageAggregator.lean`).
- The metalanguage's data structures: `MetaSet` for sets of formulas and sets
  of worlds (today the typed set `Aim.Set`), `MetaTuple`, `MetaList`,
  `MetaMultiset` and `MetaTree`.
- Nothing from `Algebra`, `NumberSystems`, `Topology` or `Analysis`.

Open decision: formula syntax needs arities, variable indices and finite
sequences. Either use Lean's `Nat` and `List` (the two-tier rule in
`MetaLanguageAggregator.lean`) or the `NaturalNumbers` interface. Pick one before writing
`FirstOrder/Syntax.lean`. `Syntax.lean` currently has its own `Arity` type,
which is a third copy of the naturals and should go either way.

## Propositional

Source: Enderton §1.1–1.7.

- [ ] Move `Syntax.lean` to `Propositional/Syntax.lean`. Keep the Enderton
      notes; delete the "STUDY HOLD" block once the new definitions replace it.
- [ ] Replace the `opaque` placeholders with: sentence symbols, connectives,
      well-formed formulas, the induction principle.
- [ ] Move `Valuation.lean` to `Propositional/Semantics.lean`: truth
      assignments, their extension to formulas, tautology, tautological
      implication.
- [ ] Move `Sentential.lean` to `Propositional/Proof.lean`.
- [ ] The laws of the connectives as a full suite (commutativity,
      associativity, distribution, De Morgan, double negation and the
      rest). Tracked as LOGIC-003 in the root `TODO.md`; the level
      (Lean's propositions or the formulas here) is not decided.
- [ ] Later: unique readability, compactness.

## FirstOrder

Source: Enderton ch. 2.

- [ ] `Predicate.lean` becomes `FirstOrder/Syntax.lean`: languages
      (signatures), terms, formulas, free variables, substitution.
- [ ] First-order syntax should be defined once. The stubs that claimed
      the same material were removed on 20 December 2026:
      `ModelTheory/Language.lean`, `ModelTheory/Structure.lean` and
      `ProofTheory/Syntax.lean`. Since that day
      `ModelTheory/LanguageStructure.lean` defines `Language` and
      `Language.Structure` after Marker, Definitions 1.1.1 and 1.1.2.
      The user, 20 December 2026: "There will be similar structures in
      logic for prop, fol, sol, as well as in proof theory. once they are
      all defined we will do some rework. but right now everything is
      independent." So this stage defines its own, and the rework waits.
- [ ] `Semantics.lean`: structures, assignments, satisfaction. (The stub
      `ModelTheory/Satisfaction.lean` was removed on 20 December 2026.)
- [ ] `Proof.lean`: one calculus first (Enderton's Hilbert system). The other
      calculi in `ProofTheory/` stay there as alternatives.
- [ ] Object-language equality: the `=` symbol and its axioms live here.
      `Equality.lean` is superseded: syntactic identity is Lean's `=` on the
      formula type, and equality of value is `Semantics.Equivalent`. See
      "Identity of syntax and equality of value" in the architecture.
      `Aim/IdentityAndEquality` is the mathematics-facing development and is
      not imported by logic.
- [ ] `Choice.lean` is not first-order logic. Move it to the set layer or
      delete it until needed.

## SecondOrder

Source: Enderton ch. 4.

- [ ] Syntax: extend first-order syntax with predicate and function
      variables and quantifiers over them. Reuse `FirstOrder`, do not copy it.
- [ ] Semantics: standard (full) semantics first; Henkin (general) semantics
      second.
- [ ] State, do not yet prove: second-order Peano arithmetic is categorical.
      This is the logic-side counterpart of the categoricity theorem for the
      `NaturalNumbers` interface.

## Modal

Source: to choose (candidates: Blackburn–de Rijke–Venema ch. 1; Hughes–Cresswell).

- [ ] Syntax: propositional formulas plus `□`, with `◇` defined.
- [ ] Semantics: Kripke frames (a type of worlds and an accessibility
      relation), models, truth at a world, validity on a frame.
      Needs binary relations: see "Depends on" below.
- [ ] Proof: system K, then T, S4, S5 as extra axioms.
- [ ] Later: frame correspondence (T ↔ reflexive, 4 ↔ transitive, …).

## Temporal

Source: to choose.

- [ ] Decide which temporal logic first. Recommendation: linear temporal logic
      (LTL), because its models are sequences indexed by the naturals.
- [ ] Syntax: propositional formulas plus `next` and `until`; `eventually` and
      `always` defined.
- [ ] Semantics: truth at a position in an infinite sequence of valuations.
- [ ] Alternative reading: tense logic as a modal logic with two operators
      over a strict order. If chosen, it builds on `Modal`, not on the
      naturals.

## Depends on

- **Relations** (binary relation on a type, reflexive/symmetric/transitive):
  needed by `Modal` semantics. Not needed by Propositional or FirstOrder.
- **Natural numbers with order**: needed by `Temporal` (LTL) only.
- **Sets** (`MetaSet`): needed everywhere for sets of formulas `Γ`.

## Cleanup when the moves are done

- [ ] `LogicAggregator.lean` imports the per-logic files instead of the flat ones.
- [ ] Delete the `.gitkeep` in each folder as it gets its first Lean file.
- [ ] Update the Logic section of `README.md`.
