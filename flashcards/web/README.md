# Foundations web review

The public entry point at https://wsollers.dev/AdventuresInMath/flashcards/ sends visitors to the Sites app, available to anyone who signs in with ChatGPT. The central GitHub Pages workflow publishes only this entry point, not the app or grading endpoint.

The source JSON remains under flashcards/content/ordered-fields. The Sites Worker serves the app and deck behind the platform authorization boundary. Do not publish personal review histories in GitHub.

The calculus supplement in flashcards/content/calculus contains 607 cards in 28 topic groups, available immediately through the Topic selector. Angle conversions have separate cards in both directions; coordinate conversions are split by direction and output coordinate. The app and grading Worker load all six collections, preserving existing Foundations IDs and browser review history.

The integrals supplement in `flashcards/content/integrals` adds 51 cards covering Riemann sums, definite integrals, integral algebra, limits of sums, and worked examples. All five topics are immediately available under Integrals.

The geometry supplement adds 239 cards. The Formalization deck adds 104 cards
and 72 checked Lean examples; see [its source and validation notes](../content/formalization/README.md).
The order-theory deck in `flashcards/content/order-theory` adds 123 cards on bounds,
extrema, suprema and infima, maximal elements, intervals and comparisons of sets; see
[its notes](../content/order-theory/README.md). It appears as the subject Order theory,
after Functions.
The complete app has 1,509 cards, with
navigation defined separately in flashcards/content/curriculum.json. Subjects
begin with Formalization, Logic, Euclidean Geometry, Analytic Geometry, Vectors, Sets, Relations,
and Functions. Derivative and integral rules are separated from standard formulas;
the Calculus I theory topics are populated, including limits, continuity, differentiation, derivative tests, Taylor theory, and integral foundations. See [coverage](../content/calculus/COVERAGE.md). Regenerate navigation using
`python flashcards/content/build_curriculum.py` after editing card collections.

At widths of 1000px and above, controls and the expandable curriculum appear in
the left sidebar. At smaller widths they collapse above the card. A subject or
topic filters the queue; clicking an individual card opens Browse mode and never
records a review. Card collections and backups remain separate
collapsible sections. Existing localStorage keys, card IDs, unlock IDs and backup
format are retained. No review migration or reset is performed.

Features: KaTeX math rendering, keyboard controls, mobile and tablet responsive layout, all cards unlocked, new/due/practice/browse modes, four ratings with deterministic spaced-review dates, local progress, JSON backup and restore, and ChatGPT-authorized access.

Review and unlock state are kept in localStorage under aim-foundations-review-v1. No account synchronization, analytics, or credentials. Deleting site data deletes review history unless it has been exported.

Each card includes an S Pen handwriting pad with finger rejection enabled by default, undo and clear controls, plus an editable answer field and optional browser speech recognition. Uncheck S Pen only to draw with a finger. Ink scales with the tablet layout and remains visible when revealing the answer; ink and text clear when changing cards or filters and are never saved or exported.

Submit answer uses the optional same-origin POST /api/grade endpoint. The Sites Worker in ../server reads handwriting and text using the OpenAI Responses API, returns advisory feedback and a transcription, and suggests a rating. A review is saved only when the user accepts a rating. Unreadable input earns no passing grade. Requests use store:false; submission sends the answer to OpenAI. A purely static GitHub Pages deployment cannot run the grader and displays a connection message while preserving the response.

The worker requires OPENAI_API_KEY as a Sites runtime secret; GRADING_MODEL defaults to gpt-4.1. Build with `node flashcards/server/build-site.mjs <Sites checkout>` from the repository root. The checkout must already have its hosting manifest and the shared site CSS/JS assets. The Sites audience is public, while the Worker requires Sites-provided ChatGPT identity on every request. Anonymous pages redirect to platform sign-in; anonymous API requests return 401. Grading uses the site owner's API key, not the visitor's ChatGPT subscription. Never put the API key in browser assets or Git.

Voice starts only after tapping Speak answer. It stops on reveal, navigation, hiding the tab, or Stop microphone. Speech recognition depends on browser support, permission and service availability; it may send audio to the browser vendor and require internet. Unsupported browsers can use keyboard dictation in the answer field. Real Samsung S Pen hardware and microphone service behavior need device verification.

All 1,386 cards are available immediately in new and practice modes, regardless of level or prerequisite history. Due mode still follows review dates. Existing backups retain their format; old unlock lists no longer restrict study. Browse mode does not grade cards.

Run checks from repository root:

  node --test flashcards/web/tests/*.test.mjs
  python3 flashcards/content/ordered-fields/validate.py

Math notation uses pinned KaTeX 0.16.22 loaded from jsDelivr. If unavailable, card text remains readable as raw LaTeX. Offline app caching is retired so requests go through authorization. The retirement service worker deletes only Foundations caches and preserves browser progress.

