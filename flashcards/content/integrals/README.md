# Integrals

51 independently reviewable cards in five topics:

- Partitions and Riemann sums: widths, tags, endpoint and midpoint sums, bounds.
- Definite Riemann integrals: the definition, integrability, Darboux criterion,
  signed area, and the fundamental theorem of calculus.
- Integral algebra and bounds: linearity, orientation, interval additivity,
  inequalities, average value, substitution, and integration by parts.
- Limits of sums as integrals: identifying widths and sample points, scaling,
  and worked polynomial, rational, root, and trigonometric limits.
- Worked sums and integral algebra: finite sums, combining known integrals,
  area, and average value.

These supplement the existing calculus cards without changing their IDs or review
history. All topics are immediately available under the Integrals subject.
Cards concern real Riemann integration on finite intervals; they do not claim
formal Lean verification.

Edit `generate.py`, then run from the repository root:

```sh
python flashcards/content/integrals/generate.py
python flashcards/content/build_curriculum.py
node --test flashcards/web/tests/*.test.mjs
```

The rendering tests require KaTeX and jsdom, as described in the web README.
