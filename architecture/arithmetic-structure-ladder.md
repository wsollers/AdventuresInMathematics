# Arithmetic structure ladder and algebraic moves

Design notes from a planning conversation on 8 December 2026. They record
ideas and plans, not commitments; agreed work belongs in [TODO.md](../TODO.md)
under stable IDs. The working draft of the volume outline also lives in a
Claude doc, *AIM Volume: Arithmetic — Structure Ladder*.

## 1. Metric spaces: ℝ first, interface generic

- ℝ is enough for now. Do not build a separate topology or metric on ℝ² yet.
- Build the generic interface (a metric space `(X, d)` with its axioms) and
  make ℝ with `d x y = |x − y|` the first instance. ℝ² over tuples
  `Fin n → ℝ` then tests the interface: it should be a small instance, not new
  theory.
- Topology waits: open balls give open sets, so a general topology class is not
  needed until a non-metrizable space appears.
- Catch: the Euclidean metric needs √ (so completeness) and Cauchy–Schwarz.
  Open question for the learner: which metrics on ℝ² are provable now from
  order and absolute value alone, and what relationship between metrics lets
  the Euclidean one replace them later without changing topological results.

Agreed order for the metric chapter (related item: ANA-001):

1. Lub and glb (definitions, uniqueness, approximation) — generic order theory
2. Balls
3. Bounded sets (contained in a ball); diameter waits for completeness
4. Interior, exterior, boundary, open and closed sets
5. Sequences and convergence, then closure via limits
6. Continuity (ε–δ, then sequential)
7. Isometry, as a special case

Dependencies to watch: uniqueness of limits uses `d x y = 0 → x = y`;
examples such as `1/n → 0` need the Archimedean property.

## 2. Order theory before the metric chapter

Prove lub/glb facts on a generic order first; ℝ inherits them.

- Use the weakest order each proof needs. Upper/lower bounds and `IsLUB` make
  sense in a preorder; uniqueness of the lub is the first use of antisymmetry.
- Define `IsLUB S a` as a predicate, not a function, so existence stays separate
  from definition. Existence of lubs is completeness and stays locked until the
  Nested Interval Property is proved.
- Duality: with an order dual, every glb lemma is a corollary of the lub lemma.
  The dual of the dual should be the original by construction.

Statement worklist (twin in brackets):

1. The upper-bound set of `S` is upward closed [lower-bound set downward closed]
2. `IsLUB S a → IsLUB S b → a = b` [glb]
3. `a` is a lub of `S` iff `a` is least in the upper-bound set [glb]
4. `S ⊆ T`, both lubs exist → `sup S ≤ sup T` [`inf T ≤ inf S`]
5. `S` nonempty, both exist → `inf S ≤ sup S`
6. A maximum of `S` is its lub [minimum is glb]
7. lub of `∅` = least element, if one exists [glb of `∅` = greatest]
8. Every nonempty set bounded above has a lub → every nonempty set bounded below
   has a glb (purely order-theoretic; hint: the set of lower bounds)

Field facts (`sup (−S) = −inf S`, ε-approximation) wait for ℝ.

## 3. How to organize theorems

Group theorems by the hypotheses they need rather than as a growing list:

- Ask which hypothesis each step uses, and build the counterexample when one is
  dropped (in a preorder two distinct lubs can exist).
- Use duality to halve the list (lub/glb, open/closed).
- Classify by equivalence: over an Archimedean ordered field, the lub property,
  nested intervals, monotone convergence, Bolzano–Weierstrass and Cauchy
  completeness are equivalent (reverse mathematics, Friedman and Simpson).
- Definitions come out of proofs (Lakatos, *Proofs and Refutations*).
- Background: Bourbaki's mother structures; universal algebra (Birkhoff, Tarski).

## 4. Strict versus non-strict order

Choose the primitive relation first; the lemmas differ under each choice:

- `≤` primitive, partial order: `a < b := a ≤ b ∧ a ≠ b`
- `≤` primitive, preorder: `a < b := a ≤ b ∧ ¬ b ≤ a` (Mathlib's choice)
- `<` primitive (irreflexive, transitive): `a ≤ b := a < b ∨ a = b`

Logical reading: `lt → le` is ∧-elimination or ∨-introduction; `le ∧ ne → lt`
is disjunctive syllogism. Exercises: `a < b → a ≠ b` (substitution meets
irreflexivity), the two strict definitions agree (antisymmetry), mixed
transitivity, and `¬ a < b ↔ b ≤ a` (first use of totality).

## 5. Arithmetic volume: the structure ladder

A structure is a carrier, a signature (operations and distinguished elements)
and laws (Prop mixins). Each theorem is filed at the weakest structure that
proves it; number systems inherit it as instances.

**Constructive track.** `(X, s)` → Dedekind–Peano `(X, 0, s)` → recursion
theorem → `+` and `×` defined on ℕ → laws proved by induction. `pred` is not
total on ℕ; that gap is what forces ℤ. (Related item: NAT-001.)

**Abstract track.** Magma → semigroup → monoid `(X, 0, +)` → commutative →
cancellative → group → abelian group; semiring → ring → commutative ring →
integral domain → field. Order track in parallel: preorder → partial → total →
ordered monoid → ordered group → ordered field. (Related item: ALG-001.)

The tracks meet when ℕ is an instance of a commutative cancellative monoid and
a commutative semiring. Key general results: general associativity (any
bracketing is equal) and general commutativity (any reordering is equal) — the
formal licence to drop brackets and reorder.

| Carrier | Highest rung | Lacks | Forces |
| --- | --- | --- | --- |
| ℕ | ordered commutative semiring, cancellative | additive inverses | ℤ |
| ℤ | ordered integral domain | multiplicative inverses | ℚ |
| ℚ | Archimedean ordered field | lub property (√2) | ℝ |
| ℝ | complete ordered field | — | — |

References: Bourbaki, *Algèbre* Ch. I (laws of composition, general
associativity), Ch. VI (ordered groups and fields); Landau, *Grundlagen der
Analysis* (Peano to ℂ, every step proved).

## 6. Algebraic moves as first-class citizens

### Fine moves (each needs only the listed structure)

| Move | Statement | Needs |
| --- | --- | --- |
| Substitution | `a = b → P a → P b` | identity logic |
| Congruence | `a = b → f a = f b` | identity logic |
| Add to both sides | `a = b → a + c = b + c` | any operation |
| Cancel from both sides | `a + c = b + c → a = b` | cancellation law |
| Multiply both sides | `a = b → a * c = b * c` | any operation |
| Divide both sides | `a * c = b * c → c ≠ 0 → a = b` | integral domain |
| Rebracket | `(a + b) + c = a + (b + c)` | associativity |
| Reorder | `a + b = b + a` | commutativity |
| Expand / factor | `a * (b + c) = a * b + a * c` | distributivity |

Adding to both sides is pure logic; removing from both sides is an algebraic
law. That asymmetry is where step-squashing hides.

### Derived moves

A coarse move is a derived rule: proved once from fine moves, then used freely.
It is stated at the weakest structure that proves it, so it typechecks only
where valid.

| Move | Statement | Requires |
| --- | --- | --- |
| `add_eqs` | `a = b → c = d → a + c = b + d` | magma |
| `cancel_common` | `a + c = b + c → a = b` | cancellative monoid |
| `cancel_common_mul` | `a * c = b * c → c ≠ 0 → a = b` | integral domain |
| `move_term` | `a + c = b ↔ a = b + -c` | group |
| `sub_eqs` | `a = b → c = d → a + -c = b + -d` | group |
| `collect` | `a * x + b * x = (a + b) * x` | semiring |
| `isolate` | `a * x + b = c → a ≠ 0 → x = (c + -b) * a⁻¹` | field |
| `add_ineqs` | `a ≤ b → c < d → a + c < b + d` | ordered cancellative monoid |
| `move_term_le` | `a + c ≤ b ↔ a ≤ b + -c` | ordered group |
| `abs_lt` | `abs a < ε ↔ -ε < a ∧ a < ε` | totally ordered group |
| `scale_ineq` | `0 < k → a ≤ b → k * a ≤ k * b` | ordered field |
| `scale_ineq_neg` | `k < 0 → a ≤ b → k * b ≤ k * a` | ordered field |
| `isolate_le` | `0 < a → (a * x + b ≤ c ↔ x ≤ (c + -b) * a⁻¹)` | ordered field |

Subtraction and division are written in their derived forms, as AGENTS.md
requires. Each move keeps its fine-move proof in the volume; left and right
twins (`cancel_common_left`) are separate named moves.

**Namespacing.** The conversation proposed namespacing moves by structure
(`Aim.Group.move_term`). AGENTS.md declares mathematics directly in
`namespace Aim`, so the structure should be recorded another way: in the
typeclass binder (which already enforces validity), in a docstring line, and by
the `aim_move` attribute below. To decide before implementation.

### Using a move in a proof

```lean
example (h : x + y = z + y) : x = z := by
  exact cancel_common h

example (h : a * x + b = c) (ha : a ≠ 0) : x = (c + -b) * a⁻¹ := by
  have hx := isolate h ha
  exact hx
```

If `h : y + x = y + z`, `cancel_common h` fails: the reorder must be its own
step (`rw [add_comm y x, add_comm y z] at h`) or a named left twin. The
squashed step becomes visible.

Unpacking a Cauchy hypothesis separates logic from algebra:

```lean
obtain ⟨N, hN⟩ := hC ε hε             -- ∀ ε and ∃ N
have h2 := hN (n+1) n hn1 hn          -- ∀ m n and the two bounds
obtain ⟨hlo, hhi⟩ := abs_lt.mp h2     -- split the absolute value
```

## 7. Lean tooling notes

- `exact?`, `apply?`, `rw?`: search lemmas in scope; suggestions are clickable.
  Caution: they also suggest Lean core lemmas (`Nat.add_comm`), which are locked
  results here. Check the namespace of every suggestion.
- `simp?` prints the `simp only [...]` lemmas actually used — exposes hidden steps.
- `set_option pp.explicit true` shows implicit arguments and instances.
- `#print axioms thm` lists `sorryAx` if any dependency is still a hole.
- `calc` chains justify each line; mixed `≤`/`<` chains need `Trans` instances.
- `show`, `conv`, `refine ⟨?_, ?_⟩` keep one move per step.
- `@[induction_eliminator]` makes `induction` use AIM's own recursor.
- Avoid `omega` and `decide` in AIM proofs: they reason about Lean's `Nat`/`Int`.
- Re-export: aggregator files (`<Folder>Aggregator.lean`), `export` for aliases,
  `private` for file-local helpers, `protected` for always-qualified names.

## 8. Tooling plans (not yet agreed TODO items)

### `moves?` tactic

- Register a label attribute `aim_move` (`register_label_attr`).
- Tag each derived move `@[aim_move]` at its weakest structure.
- `moves?` tries each tagged declaration against the goal; it keeps a move when
  the rewrite or unification succeeds and the structure instance is found.
- Report hits with `TryThis.addSuggestion` so they are clickable in VS Code.
- Extend to `moves? at h1 h2` for two-hypothesis moves (`add_eqs`, `add_ineqs`).
- Group output by structure. Test: `move_term` appears for ℤ, not for ℕ.
- Only tagged moves are searched, so no locked core lemma is ever suggested.
- Home: `Aim/Common/Tactics.lean` or a sibling tactic file, importing only Lean.

### ProofWidgets

- Study how a widget pairs Lean-side RPC methods with a React component.
- Check the dependency cost of ProofWidgets without Mathlib.
- Prototype a moves panel grouped by structure, each move with its fine-move
  unrolling; keep it only if it adds enough over `TryThis` suggestions.
