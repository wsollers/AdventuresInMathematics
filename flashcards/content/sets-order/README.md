# Sets, order, bounds, intervals and balls, relations

468 cards in 27 topics, written from the Lean sources under `Aim/`.

| Subject in the app | Cards | Lean sources |
|---|---|---|
| Sets | 196 | `Aim/SetTheory/` |
| Order theory | 119 | `Aim/OrderTheory/`, except the two files below |
| Bounds and extrema | 46 | `Aim/OrderTheory/Bounds/Bounds.lean`, `Completeness.lean` |
| Intervals and balls | 56 | `Aim/OrderTheory/Intervals.lean`, `Aim/MetricSpaces/Spaces/` |
| Relations | 51 | `Aim/Relations/`, and the names `Aim/Relations/Functions/` defines from them |

Sets and Relations already had a "foundations" topic from the ordered-fields
deck; the new topics follow it. The other three subjects are new and come
after Functions.

## What a card is

A definition card asks for the definition. A theorem card asks for the
statement, in ordinary notation. 402 cards name the Lean declaration they
state; the name is in the explanation and in the source box, with a link to
the file. The remaining 66 name none; most are concept, notation, example and
counterexample cards. Eighteen of those state a standard fact that the project
has not yet declared, most of them planned under BND-001; each says so in its
explanation.

A card is not a proof. Many of the declarations are learner exercises and
still hold `sorry`. No card gives a proof of one, so no learner exercise is
completed by this deck. Where a Lean docstring states the idea of a proof (for
example that `exists_isGLB` applies the least-upper-bound property to the set
of lower bounds), the card repeats the docstring and adds nothing.

Not covered: `Aim/OrderTheory/OrderDual.lean`, which was being written when
the deck was made; the ball statements parked in `MetricBallsParked.lean`;
equivalence relations, composition and the kinds of relations, which the
project has not written.

## Source and checks

`generate.py` writes the card JSON, `manifest.json` and `unlock-levels.json`.
The card text is in `cards_sets.py`, `cards_order.py`, `cards_bounds.py`,
`cards_intervals.py` and `cards_relations.py`. A row is

```text
key | front | back | declaration | note
```

and `generate.py` documents the markers for the kind of card.

The generator stops with an error when a named declaration is not declared in
the file the row names. So after a Lean rename or move, regenerating says which
cards to change. It does not compare the statement on a card with the Lean
statement: that was done by reading, once, on 11 December 2026.

Card IDs are `aim.<subject>.<topic>.<key>` and are stable: review history in
the browser is keyed by them. Change a key only to retire a card.

Regenerate and check from the repository root:

```text
python flashcards/content/sets-order/generate.py
python flashcards/content/build_curriculum.py
node --test flashcards/web/tests/*.test.mjs
```

The web tests need jsdom and KaTeX, as for the other decks (`JSDOM_PATH`,
`KATEX_PATH`). The counts in `curriculum.test.mjs` and `dom.test.mjs` change
when cards are added.
