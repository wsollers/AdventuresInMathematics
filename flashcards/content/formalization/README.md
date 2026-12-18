# Formalization

108 cards in eleven topics, displayed before Logic and mathematical language.
The deck covers proof states, basic moves, connective introduction and elimination,
quantifiers, negation, equality, definitions, proof structure, set interfaces,
Lean's ordered pair, and common errors. All cards are immediately available; existing review IDs and
storage remain unchanged.

`generate.py` owns both the card JSON and `Examples.lean`. Its 74 executable
answers are checked in Lean 4.32.1 with Lean, `Aim.Common.Tactics`,
`Aim.Common.AimTactic`, and the set
membership interface. Conceptual and intentionally incorrect snippets are
explanations, not standalone proofs. The set examples may depend transitively on
learner `sorry` declarations; checking these examples is not a proof audit of
the imported mathematics. No learner exercise is completed by this deck.

`obtain` and `rcases` are available in the pinned environment. `use` is not;
the witness cards teach `refine ⟨a, ?_⟩` and `exact ⟨a, ha⟩` instead. Classical
steps are explicitly identified. The project `contrapositive` tactic requires
`Aim.Common.AimTactic`.

Regenerate and check from the repository root:

```text
python flashcards/content/formalization/generate.py
python flashcards/content/build_curriculum.py
lake build Aim.Common.Tactics Aim.Common.AimTactic Aim.SetTheory.Theorems.Membership
lake env lean flashcards/content/formalization/Examples.lean
python scripts/check_conventions.py
node --test flashcards/web/tests/*.test.mjs
```

## Built-ins the project writes that no card shows

```text
python scripts/check_builtins.py
```

This builds the project and, if the build succeeds, lists two kinds of Lean
built-in that the project's files write and no card of this deck shows:
declarations of Lean's core library, such as `congrArg` or `if_pos`, and
tactics, such as `by_cases`. Each line gives the number of uses and the first
place. For a core declaration it also gives the statement as Lean prints it.
`--known` adds the built-ins a card already shows. `--all` adds the core
declarations a proof depends on without writing them, which a tactic or a
notation put there.

Lean reports which core declarations each project declaration depends on, from
the compiled project. Whether the name is written, and whether a card shows
it, are text matches. The list is a report and not a rule: the command exits
with status 0 unless `--strict` is given, and CI does not run it.

The web test suite needs jsdom and KaTeX, as for the existing decks. The web app
renders Lean cards as plain, whitespace-preserving text. The grader gives
advisory feedback and accepts equivalent proofs; it does not execute Lean.
