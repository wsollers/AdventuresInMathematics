# Formalization

84 cards in ten topics, displayed before Logic and mathematical language.
The deck covers proof states, basic moves, connective introduction and elimination,
quantifiers, negation, equality, definitions, proof structure, set interfaces,
and common errors. All cards are immediately available; existing review IDs and
storage remain unchanged.

`generate.py` owns both the card JSON and `Examples.lean`. Its 57 executable
answers are checked in Lean 4.32.1 with Lean, `Aim.Common.Tactics`, and the set
membership interface. Conceptual and intentionally incorrect snippets are
explanations, not standalone proofs. The set examples may depend transitively on
learner `sorry` declarations; checking these examples is not a proof audit of
the imported mathematics. No learner exercise is completed by this deck.

`obtain` and `rcases` are available in the pinned environment. `use` is not;
the witness cards teach `refine ⟨a, ?_⟩` and `exact ⟨a, ha⟩` instead. Classical
steps are explicitly identified. The project `contrapositive` tactic requires
`Aim.Common.Tactics`.

Regenerate and check from the repository root:

```text
python flashcards/content/formalization/generate.py
python flashcards/content/build_curriculum.py
lake build Aim.Common.Tactics Aim.SetTheory.Theorems.Membership
lake env lean flashcards/content/formalization/Examples.lean
python scripts/check_conventions.py
node --test flashcards/web/tests/*.test.mjs
```

The web test suite needs jsdom and KaTeX, as for the existing decks. The web app
renders Lean cards as plain, whitespace-preserving text. The grader gives
advisory feedback and accepts equivalent proofs; it does not execute Lean.
