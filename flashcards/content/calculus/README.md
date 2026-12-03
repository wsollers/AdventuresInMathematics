# Calculus reference flashcards

524 cards in 28 independent topics: the original 285 reference cards cover angles; trigonometric definitions,
identities and calculus; hyperbolic definitions and calculus; coordinate systems;
exponential/logarithmic definitions and calculus; general calculus rules; algebra;
limits and series; complex exponentials.

The 239 added theory cards cover Calculus I definitions and theorems through
definite integration/FTC, plus Taylor theory and higher-derivative tests.
See [the coverage index](COVERAGE.md) for the complete scope, set counts,
references and conventions. The new source is `theory.py`, called by `generate.py`.

Every angle conversion has a separate reverse card. Coordinate conversions are
split by direction and by output coordinate. Spherical coordinates use theta for
azimuth and phi for the angle down from the positive z-axis. Derivatives and
trigonometric limits use radians. Antiderivatives include the integration constant.

The app loads these topics alongside Foundations, with all calculus topics
available immediately. Existing Foundations card IDs, progress storage and
backup compatibility are preserved. All cards are unlocked. These cards do not claim formal Lean verification.

Edit `generate.py`, then run `python flashcards/content/calculus/generate.py`
from the repository root. Generated JSON is checked in for review and deployment.
Run `node --test flashcards/web/tests/*.test.mjs` for content, rendering and app
checks (requires KaTeX 0.16.22 and jsdom; KATEX_PATH and JSDOM_PATH can select local
installations).
