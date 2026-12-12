# Order theory: bounds, extrema and intervals

123 independently reviewable cards in six topics, shown as the subject
Order theory after Functions:

| Topic | Cards | Lean source |
|---|---:|---|
| Upper and lower bounds | 19 | `Aim/OrderTheory/Bounds.lean`, sections 1 to 3 and 7 |
| Extrema: greatest and least elements | 13 | `Bounds.lean`, sections 4 and 10 |
| Suprema and infima | 26 | `Bounds.lean`, sections 5 and 8 to 10; `Completeness.lean` |
| Maximal and minimal elements | 14 | `Bounds.lean`, sections 6 and 11; `Chains.lean`, section 5 |
| Intervals | 32 | `Intervals.lean`, `Between.lean` |
| Comparing sets and intervals | 19 | `SetOrder.lean`, `Intervals.lean` |

All topics are immediately available. Card IDs begin `aim.ordertheory.`, so
no existing ID, unlock level or review history changes.

## What a card is

- A definition, a theorem statement, a naming rule, or a worked example or
  counterexample, usually in the real numbers.
- Each card links to its Lean file, and its explanation gives the Lean name
  when the card is about one declaration.
- Statements follow the Lean sources: a card names the law of order a
  theorem needs (antisymmetric, a preorder, a total order) and nothing more.

## What a card is not

- It is not a claim that the Lean proof is complete. Many of the theorems
  are open learner exercises (`sorry`).
- It does not give the proof of a learner exercise. Reasons are given only
  for concrete examples, such as why $(0,1)$ has no greatest element.

The older Foundations deck has four cards on the same definitions, stated
for an ordered field with a predicate in place of a set
(`aim.orderedfields.05.lower`, `.inf`, `.tex-020`, `.tex-021`). They are
unchanged.

## Editing

Edit `generate.py`, then run from the repository root:

```sh
python flashcards/content/order-theory/generate.py
python flashcards/content/build_curriculum.py
node --test flashcards/web/tests/*.test.mjs
```

Each card is one line: `key | type | declaration | front | back`. The
generator fails if a declaration is not declared in the Lean file the card
links to, so a renamed Lean declaration is caught when the deck is
regenerated. The rendering tests require KaTeX and jsdom, as described in
the web README. After adding or removing cards, update the totals in
`flashcards/web/tests/dom.test.mjs`.
