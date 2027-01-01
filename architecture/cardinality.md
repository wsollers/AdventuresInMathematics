# Cardinality: Finite, Equinumerous, and Countable Sets

This is the design for backlog item CARD-001. It covers finite and infinite
sets, equinumerosity and domination, counting with natural numbers, countable
and uncountable sets, and the topics that depend on them. It does not
authorize implementation, and its open decisions are not yet settled.

The definitions below were typechecked against `Aim.Set` and the
`NaturalNumbers` interface in a scratch file on 30 November 2026. Relations
and the set-relative function properties do not exist yet, so the scratch
file declared them as
[relations-functions-maps.md](relations-functions-maps.md) specifies them,
and it declared `<` on the natural numbers as a bare assumption. Where this
file says a statement was proved there, it was; every other statement is
listed from the sources and has not been proved in Lean. No Lean file was
added to the project.

**State on 15 December 2026.** Layer 0 is written:
`Aim/SetTheory/Finite.lean` and `Aim/SetTheory/Theorems/Finite.lean`
(18 statements, all open). Two things differ from the code block under
"Layer 0" below: the two rules are `protected`, so they are written
`Finite.empty` and `Finite.insert`; and the difference of sets is named
`sdiff`, as in the project's `mem_sdiff_iff`. The order on the natural
numbers, listed below as missing, is written and proved. The rest of this
file is as it was on 30 November and 6 December. Details are in CARD-001
in `TODO.md`.

Sources: Enderton, *Elements of Set Theory*, chapter 6: equinumerosity
(p. 129), Cantor's theorem (p. 132), finite sets (p. 133), the pigeonhole
principle (p. 134), domination (p. 145), the Schröder–Bernstein theorem
(p. 147), and countable sets (p. 159).

## Requirements

1. A statement reads as the textbook writes it: "`S` is finite", "`S` and `T`
   are equinumerous", "the rationals are countable".
2. The two sets being compared may lie in different types. Cantor's theorem
   compares `S : Set X` with `𝒫 S : Set (Set X)`.
3. "Finite" does not mention the natural numbers. Order theory and topology
   use finite sets and should not import a number system to do so.
4. A notion that does need natural numbers is stated against the
   `NaturalNumbers` interface and never against one construction.
5. Each use of the axiom of choice is marked.
6. Analysis does not wait for cardinal numbers. It needs "finite",
   "countable" and "uncountable" as properties of sets, and nothing more.

## The design on one page

There are four layers. Each is useful on its own and each has different
prerequisites.

| Layer | Content | Needs |
| --- | --- | --- |
| 0. Finite sets | `Finite`, `Infinite`, induction on finite sets | sets only |
| 1. Equinumerosity | `Equinumerous`, `Dominated`, `StrictlyDominated`; Cantor's theorem; Schröder–Bernstein | relations and functions (SET-001) |
| 2. Counting | `HasCard S n`, the pigeonhole principle, a finite set has exactly one size | layers 0 and 1, and an order on the naturals |
| 3. Countable sets | `Countable`, `CountablyInfinite`, `Uncountable` | layers 1 and 2, addition on the naturals, choice for some results |
| 4. Cardinal numbers | `card S` as an object, `ℵ₀`, cardinal arithmetic | deferred; placed with the ordinals (ORD-001) |

```
  sets ───────────────▶ 0. finite sets ──────────────┐
    │                                                ▼
    ├──▶ relations ──▶ 1. equinumerosity ──▶ 2. counting ──▶ 3. countable
    │    functions                              ▲                ▲
    │                                           │                │
  naturals: recursion ──▶ order ────────────────┘   addition ────┘
```

## Layer 0: finite sets

```lean
inductive Set.Finite {X : Type u} : Set X → Prop
  | empty : Set.Finite ∅
  | insert (a : X) {S : Set X} (h : Set.Finite S) : Set.Finite (insert a S)

def Set.Infinite {X : Type u} (S : Set X) : Prop := ¬ S.Finite
```

A set is finite when it can be built from the empty set by adding one element
at a time. The finite sets are the smallest collection that contains `∅` and
is closed under `insert`.

This is not Enderton's definition, which is "equinumerous to some natural
number" (p. 133). The reason is requirement 3. Enderton's form needs
functions and an ordered system of natural numbers before the word can be
used, and every statement that says "finite" would carry that system as a
parameter. The form above needs sets only. Enderton's form becomes the
theorem that joins layers 0 and 2:

    S.Finite ↔ ∃ n : N, S.HasCard n

**Induction on finite sets** is the recursor of the definition: a property
that holds of `∅`, and of `insert a S` whenever it holds of a finite `S`,
holds of every finite set. It is the proof method for the whole layer.

Statements of the layer:

- `∅`, `{a}` and `{a, b}` are finite.
- A subset of a finite set is finite (classical: the proof asks whether the
  added element belongs to the subset).
- The union of two finite sets is finite. So are the intersection and the
  difference of a finite set with any set.
- The union of a finite collection of finite sets is finite.
- `S ∪ T` is infinite when `S` is, and `S \ T` is infinite when `S` is
  infinite and `T` is finite.

The image of a finite set under a function is finite, and so is the power
set of a finite set. Both are stated with `image` and belong with layer 1.

What layer 0 gives other subjects, before any function or number exists:

- **Order theory.** A finite nonempty chain has a greatest and a least
  element. A finite nonempty set in a partial order has a maximal element.
  Both are proved by induction on finite sets. Width, height and Dilworth's
  theorem count elements and wait for layer 2.
- **Topology.** A finite subcover is a finite subcollection that covers.

## Layer 1: equinumerosity and domination

```lean
/-- A one-to-one correspondence between `S` and `T`, as a set of pairs. -/
def Set.Equinumerous {X : Type u} {Y : Type v} (S : Set X) (T : Set Y) : Prop :=
  ∃ R : Relation X Y, R.IsFunctionGraph S T ∧ R.Injective ∧ R.SurjectiveOn T

def Set.Dominated {X : Type u} {Y : Type v} (S : Set X) (T : Set Y) : Prop :=
  ∃ R : Relation X Y, R.IsFunctionGraph S T ∧ R.Injective

def Set.StrictlyDominated {X : Type u} {Y : Type v} (S : Set X) (T : Set Y) : Prop :=
  S.Dominated T ∧ ¬ S.Equinumerous T
```

`S` and `T` are equinumerous when there is a one-to-one function from `S`
onto `T`, and `S` is dominated by `T` when there is a one-to-one function
from `S` into `T`. These are Enderton's definitions (pp. 129 and 145), with
the function held as its graph, which is how Enderton holds every function.

### Why the function is a graph

The definition could quantify over a function at any of the three levels of
SET-001. Two of them have a cost.

- **A bare function**, `∃ f : X → Y, BijOn f S T`, is wrong. The empty subset
  of `Unit` and the empty subset of `Empty` are equinumerous, but no function
  from `Unit` to `Empty` exists. A bare function is defined on the whole type,
  and the type can be too large for the codomain even when the set is not.
  Both facts were checked in the scratch file.
- **A map**, `∃ φ : Map S T, φ.Bijective`, is correct. Symmetry then needs the
  inverse of a map, which is built by unique choice, and the definition
  waits for stages 3 to 7 of SET-001.
- **A graph** is correct and needs only stages 0 to 2. Symmetry is the
  converse relation and transitivity is composition of relations. In the
  scratch file `refl`, `symm` and `trans` were proved and depend on no axiom.

The graph is the definition. The other two levels are how it is used:

- `BijOn f S T → S.Equinumerous T`. This is the working rule: to show two
  sets equinumerous, give a function and prove it is a bijection between
  them. It was proved in the scratch file and depends on no axiom.
- `MapsTo f S T → InjOn f S → S.Dominated T`.
- `S.Equinumerous T ↔ ∃ φ : Map S T, φ.Bijective` (unique choice, left to
  right).
- For whole types: `(Set.univ : Set X).Equinumerous (Set.univ : Set Y) ↔
  ∃ f : X → Y, Bijective f` (unique choice, left to right).

### Statements

- Equinumerosity is reflexive, symmetric and transitive.
- Domination is reflexive and transitive. `S ⊆ T → S.Dominated T`.
  Equinumerous sets dominate each other.
- `S.Dominated T` exactly when `S` is equinumerous to a subset of `T`.
- **Cantor's theorem.** `¬ S.Equinumerous (𝒫 S)`, and `S.StrictlyDominated (𝒫 S)`.
  The power-set file leaves the function form, that no function maps a set
  onto its power set, to `Aim/Relations/Functions`. This is its statement about sizes.
- **Schröder–Bernstein.** `S.Dominated T → T.Dominated S → S.Equinumerous T`.
- The image of a finite set is finite, the power set of a finite set is
  finite, and a set dominated by a finite set is finite.
- For a nonempty `T`: `T.Dominated S` exactly when some function maps `S`
  onto `T` (choice, right to left).
- Any two sets are comparable under domination (choice; it is equivalent to
  the axiom).

Schröder–Bernstein has two standard proofs with different prerequisites.
Enderton's builds a sequence of sets by recursion on the natural numbers
(p. 147), so it needs `recurse`. The other applies a fixed-point lemma to a
monotone function from `𝒫 S` to `𝒫 S`, so it needs only sets and inclusion,
and the lemma belongs to order theory. The choice is made when the theorem
is stated.

## Layer 2: counting

```lean
def initialSegment {N : Type w} [NaturalNumbers N] (n : N) : Set N :=
  {k | k < n}

def Set.HasCard {X : Type u} {N : Type w} [NaturalNumbers N]
    (S : Set X) (n : N) : Prop :=
  S.Equinumerous (initialSegment n)
```

`S.HasCard n` says that `S` has exactly `n` elements. It is a relation
between a set and a number, as `IsLUB S a` is a relation until a supremum
function exists. Both definitions need `<` on the natural numbers, which the
interface does not have yet.

Statements:

- **Pigeonhole principle.** `initialSegment n` is not equinumerous to a
  proper subset of itself (Enderton, p. 134).
- A finite set is not equinumerous to a proper subset of itself.
- `S.HasCard m → S.HasCard n → m = n`.
- `S.Finite ↔ ∃ n : N, S.HasCard n`. This is Enderton's definition of finite.
- `∅` has `0` elements. If `a ∉ S` and `S` has `n` elements, `insert a S` has
  `succ n`.
- A subset of a set with `n` elements has at most `n`, and exactly `n` only
  when it is the whole set.
- The set of natural numbers is infinite.
- The sizes of a disjoint union and of a product. These need addition and
  multiplication on the natural numbers.

## Layer 3: countable sets

```lean
def Set.Countable {X : Type u} (N : Type w) [NaturalNumbers N] (S : Set X) : Prop :=
  S.Dominated (Set.univ : Set N)

def Set.CountablyInfinite {X : Type u} (N : Type w) [NaturalNumbers N] (S : Set X) : Prop :=
  S.Equinumerous (Set.univ : Set N)

def Set.Uncountable {X : Type u} (N : Type w) [NaturalNumbers N] (S : Set X) : Prop :=
  ¬ S.Countable N
```

A set is countable when it is dominated by the natural numbers (Enderton,
p. 159). The system of natural numbers is an argument, as it is in
`Archimedean N F`. That every system gives the same countable sets is a
theorem, and it needs the fact that any two systems are isomorphic.

Statements:

- A finite set is countable. A subset of a countable set is countable.
- A set is countable exactly when it is finite or countably infinite. This
  needs the least-element principle for sets of natural numbers.
- A nonempty set is countable exactly when it is the range of a sequence.
  The axiom of choice is not needed (Enderton, p. 156): the natural numbers
  supply a least preimage. This needs the least-element principle.
- The product of the natural numbers with themselves is countably infinite.
  This needs a pairing function, hence arithmetic.
- The union and the product of two countable sets are countable.
- **A countable union of countable sets is countable** (Enderton, Theorem 6Q,
  p. 159). This needs choice: one enumeration is chosen for each member.
- Every infinite set has a countably infinite subset, and a set is infinite
  exactly when it is equinumerous to a proper subset of itself (choice).
- `𝒫 S` is uncountable when `S` is countably infinite. This is Cantor's
  theorem.

Three results state countability of a number system and live with that
number system, importing this layer: the integers and the rationals are
countable, and a complete ordered field is uncountable.

### Power sets and unions

For [CARD-002](../TODO.md#card-002--uncountable-collections-of-countable-sets-and-their-unions),
prove the following results alongside the layer 3 statements above.

1. If `S` is countable and `C ⊆ 𝒫 S`, then `⋃₀ C` is countable, regardless
   of the size of `C`. Use `subset_powerset_iff_sUnion_subset` to get
   `⋃₀ C ⊆ S`. This argument needs no countable choice.
2. If `S` is countably infinite, then `𝒫 S` is uncountable by Cantor's
   theorem, every member of `𝒫 S` is countable, and `⋃₀ 𝒫 S` is countably
   infinite by `sUnion_powerset`, which gives `⋃₀ 𝒫 S = S`. Both set lemmas are in
   [Powerset.lean](../Aim/SetTheory/Theorems/Powerset.lean).
3. For the other outcome, take an uncountable set `U`, for example
   `U = 𝒫 S` from the preceding example. Prove that the collection of
   singletons `{x}` for `x ∈ U` is equinumerous with `U` and has union
   `U`. Every member is finite, yet the union is uncountable.

Keep the countable union theorem above separate. It assumes the collection
itself is countable and uses countable choice to select enumerations.

## Layer 4: cardinal numbers

Deferred. A cardinal number is what equinumerous sets have in common. Making
it an object needs either a quotient of sets by equinumerosity, with the
bridge to Lean's `Quotient` that SET-001 defers and care about universes, or
the ordinals. Neither is needed by anything planned. Since 6 December 2026
the recorded route is the ordinals: a cardinal number is an initial ordinal,
and the layer is written in `Aim/Ordinals`, not here (see
[where ordinals and cardinal numbers go](#where-ordinals-and-cardinal-numbers-go)).
Until then:

| Written | Stated as |
| --- | --- |
| `card S = card T` | `S.Equinumerous T` |
| `card S ≤ card T` | `S.Dominated T` |
| `card S < card T` | `S.StrictlyDominated T` |
| `card S = n` | `S.HasCard n` |
| `card S ≤ ℵ₀` | `S.Countable N` |

A function `card` on finite sets, returning the number, is the first step
when a statement needs to compute with sizes. It is built by unique choice
from the uniqueness theorem of layer 2.

## Related topics

| Topic | Where it belongs | Waits for |
| --- | --- | --- |
| Induction on finite sets | layer 0 | nothing |
| Finite chains; maximal elements of finite sets | `Aim/OrderTheory`, after `Chains.lean` | layer 0 |
| Finite subcovers and compactness | `Aim/Topology` | layer 0 |
| Images and preimages of finite sets | layer 1 | SET-001 stage 3 |
| Cantor's theorem | layer 1 | SET-001 stages 3 and 4 |
| Schröder–Bernstein | layer 1 | `recurse`, or the fixed point of a monotone operator on sets (`generatedSet`, proved) |
| Pigeonhole principle | layer 2 | order on the naturals |
| Width, height, Dilworth's and Mirsky's theorems | `Aim/OrderTheory` | layer 2 |
| Sums and products over a finite set | `Aim/Analysis` | layer 2 and recursion |
| Dimension of a vector space | `Aim/Algebra/FiniteVectorSpaces` | layer 2 |
| Sequences, subsequences, enumerations | `Aim/Analysis` | layer 3 |
| The rationals are countable | the rationals | layer 3 |
| The reals are uncountable | `CompleteOrderedField` theorems | layer 3 |
| Well-ordered sets, initial segments, transfinite induction | `Aim/OrderTheory/WellOrder.lean` (ORD-001) | a total order (present) |
| Zorn's lemma, Hausdorff maximal principle, well-ordering theorem | `Aim/OrderTheory`, with choice | chains (present), the axiom of choice |
| Any two sets are comparable under domination | layer 1 | Zorn's lemma |
| Ordinals, cardinal numbers as objects, cardinal arithmetic | `Aim/Ordinals` (ORD-001) | well-ordered sets; layers 1 to 3 for `ω₁` and the alephs |
| The continuum hypothesis | not planned | cardinal numbers |

## Dependencies

What each prerequisite is, where it is tracked, and its state on
30 November 2026.

| Prerequisite | Tracked by | State | First needed by |
| --- | --- | --- | --- |
| `Aim.Set`, `insert`, `𝒫`, collections | set interface | present | layer 0 |
| Product of sets, `Relation`, `IsFunctionGraph`, `Injective`, `SurjectiveOn`, `inverse`, `comp` | SET-001, stages 0 to 2 | designed, not written | layer 1 definitions |
| `image`, `MapsTo`, `InjOn`, `SurjOn`, `BijOn`, `Injective`, `Bijective` | SET-001, stages 3 and 4 | designed, not written | layer 1 working rules, Cantor |
| `Map`, its inverse | SET-001, stages 5 to 7 | designed, not written | one bridge theorem only |
| `recurse` and its two equations | `Aim/PeanoSystem/Theorems/Recursion.lean` | stated; the recursion theorem is an open exercise | Schröder–Bernstein (one proof), enumerations |
| `<` and `≤` on the naturals, a total order | [natural-numbers.md](natural-numbers.md), scope item 3, plan stage 1b | planned, not written | layer 2 |
| Addition on the naturals | natural-numbers.md, scope item 2, plan stage 6 | planned, not written | size of a union, pairing |
| Multiplication | natural-numbers.md, plan stage 8 | planned, not written | size of a product; one form of pairing |
| Strong induction, least-element principle | natural-numbers.md, plan stage 1b | planned, not written | "countable is finite or countably infinite" |
| Any two systems of naturals are isomorphic | natural-numbers.md, plan stage 3 | planned, not written | `Countable` does not depend on `N` |
| The axiom of choice, as a named statement | SET-001, the indexed product; `Aim/Logic/Choice.lean` is empty | designed, not written | the results marked choice |
| Chains, maximal elements | `Aim/OrderTheory/Chains.lean`, `Bounds.lean` | present, as exercises | finite chains, Zorn's lemma |
| A fixed point of a monotone function on `𝒫 S` | IND-001, layer 1: `Aim/Induction/GeneratedSet.lean` | the least fixed point of a monotone operator on sets is proved there (noted 6 December 2026); its use in this proof is not checked in Lean. The general lemma for a complete lattice is LAT-001, not written | Schröder–Bernstein (other proof) |
| Bridge from classes to Lean's `Quotient` | SET-001, deferred | deferred | layer 4 |

Layer 0 depends on nothing that is missing. Layer 1 is blocked by SET-001.
Layers 2 and 3 are blocked by SET-001 and by the natural-number order.

This design gives three deferred items their first consumer: strong
induction, the isomorphism of any two systems of naturals, and
multiplication.

## Classical reasoning

The three principles are those named in
[relations-functions-maps.md](relations-functions-maps.md#classical-reasoning).

| Statement | Principle |
| --- | --- |
| A subset of a finite set is finite | case analysis: whether the added element is in the subset |
| `S.Equinumerous T → ∃ φ : Map S T, φ.Bijective` | unique choice |
| `card` on finite sets | unique choice |
| A surjection from `S` onto `T` gives `T.Dominated S` | axiom of choice |
| A countable union of countable sets is countable | axiom of choice (countable choice suffices) |
| An infinite set has a countably infinite subset | axiom of choice (countable choice suffices) |
| Any two sets are comparable under domination | axiom of choice (equivalent to it) |

The definitions use none of them. Neither do the equivalence laws of
equinumerosity or the rule `BijOn f S T → S.Equinumerous T`: the scratch
proofs of those depend on no axiom. The principle behind each remaining
statement is recorded when it is stated in Lean.

## Files and namespaces

```
Aim/SetTheory/Finite.lean       Set.Finite, Set.Infinite
Aim/SetTheory/Theorems/Finite.lean        induction on finite sets, closure laws
Aim/Cardinality/Interface/Equinumerous.lean   Equinumerous, Dominated, StrictlyDominated
Aim/Cardinality/Interface/Counting.lean       initialSegment, HasCard
Aim/Cardinality/Interface/Countable.lean      Countable, CountablyInfinite, Uncountable
Aim/Cardinality/Theorems/...
Aim/Cardinality/CardinalityAggregator.lean
```

Finite sets are in `Aim/SetTheory` because they need nothing else. The rest
is a sibling folder, `Aim/Cardinality`: it consumes sets, relations,
functions and the natural numbers, and none of those import it.

The definitions are properties of a set and are declared in `Aim.Set`, as
`Set.Nonempty` and `Set.Disjoint` are, so that `S.Finite` and
`S.Countable N` can be written.

## Where ordinals and cardinal numbers go

Recorded on 6 December 2026, when the user named cardinality and the ordinal
numbers as the next area, as preparation for measure theory. The user agreed
to this layout. It is a layout only: no definition or statement of
well-ordered sets or ordinals is designed, nothing was typechecked, and no
Lean file was added. It is tracked as ORD-001.

| Content | Where |
| --- | --- |
| Finite and infinite sets | `Aim/SetTheory/Finite.lean`, `Theorems/Finite.lean` (layer 0, above) |
| Equinumerosity, domination, counting, countable sets | `Aim/Cardinality/` (layers 1 to 3, above) |
| Well-ordered sets, initial segments, transfinite induction | `Aim/OrderTheory/WellOrder.lean` |
| Zorn's lemma, Hausdorff maximal principle, well-ordering theorem | `Aim/OrderTheory/`, marked as using choice |
| Ordinals as objects: successor and limit ordinals, arithmetic, `ω₁` | `Aim/Ordinals/`, with `Interface`, `Constructions` and `Theorems` |
| Cardinal numbers as objects, the alephs, cardinal arithmetic (layer 4) | `Aim/Ordinals/`, as initial ordinals |

Reasons:

- **Not in `Aim/SetTheory`.** Enderton treats all of it as set theory, but
  the set layer excludes relations, functions and order
  ([set interfaces](set-interfaces.md#rules)), and these topics need all
  three and the natural numbers.
- **Well-ordered sets are order theory.** Being well ordered is a property
  of an order, and transfinite induction is stated on any well-ordered set
  before an ordinal exists. `Aim/Ordinals` adds the ordinals as objects.
- **Cardinal numbers go with the ordinals.** A cardinal number is an initial
  ordinal: the least ordinal equinumerous to the set (Enderton, chapter 7;
  not page-checked). The imports then run one way, `Aim/Cardinality` into
  `Aim/Ordinals`, and layers 1 to 3 never mention an ordinal. The
  alternative is the quotient of sets by equinumerosity, which needs the
  deferred bridge to Lean's `Quotient` and care about universes; it would
  keep layer 4 in `Aim/Cardinality` and not need the ordinals. Every set
  has a cardinal number only with the well-ordering theorem, so the
  initial-ordinal route uses choice.
- **Two constructions of the ordinals.** The order types of well-ordered
  sets can be built on the typed set. The von Neumann ordinals need sets
  whose elements are sets, so they wait for SET-002.

Import order: sets, then relations and functions, then `Aim/Cardinality`
layers 1 to 3; well-ordered sets in `Aim/OrderTheory` beside them;
`Aim/Ordinals` after both.

### What measure theory uses

This is a reading of the standard development, not checked against a
measure theory book in the library.

| Used for | What it needs |
| --- | --- |
| σ-algebras, countable additivity, null sets | countable and uncountable sets, a countable union of countable sets (layer 3, with choice) |
| The σ-algebra generated by a collection | the set generated by a monotone operator (IND-001, layer 1); not checked against this use |
| A set that is not measurable (Vitali) | the axiom of choice, no ordinals |
| Hahn–Banach, later | Zorn's lemma |
| The Borel hierarchy, the number of Borel sets, counterexamples on `ω₁` | ordinals |

So layers 0 to 3 are the prerequisite for measure theory. The ordinals are
needed only for the last row and can follow at their own pace.

## Conventions to record

Add to `Aim/Common/conventions.json` when the first file is written.

| Standard | Lean | Why |
| --- | --- | --- |
| `A ≈ B`, `|A| = |B|` | `S.Equinumerous T` | `≈` is Lean's notation for `HasEquiv`, which compares two elements of one type |
| `A ≼ B`, `|A| ≤ |B|` | `S.Dominated T` | no cardinal numbers |
| `|A| = n` | `S.HasCard n` | the size is a relation until a function is defined |
| `n` as the set `{0, …, n − 1}` | `initialSegment n` | a natural number is not a set |
| `ω`, `ℕ` as a set | `(Set.univ : Set N)` | a type is not a set |

`≼` and `≺` are free in Lean. Whether to introduce them, scoped to `Aim`, is
decision 5 below.

## Stages

Each stage is definitions with their statements. The next stage starts when
the current one is mostly proved and every statement the next depends on is
proved.

0. Finite sets. Can start now.
1. `Equinumerous`, `Dominated`, their laws. After SET-001 stages 0 to 2.
2. The function rules, images of finite sets, Cantor's theorem,
   Schröder–Bernstein. After SET-001 stages 3 and 4.
3. Counting and the pigeonhole principle. After the order on the naturals.
4. Countable sets. After addition on the naturals. The statements that need
   strong induction, the isomorphism of systems of naturals, or choice are
   stated when those exist.

## Open decisions

Each has a recommendation, which the design above follows. None is settled.

1. **The definition of finite.** Recommended: the inductive form, with
   Enderton's as the theorem `S.Finite ↔ ∃ n : N, S.HasCard n`. The
   alternative makes Enderton's form the definition; "finite" then needs
   functions and an ordered `N`, and carries `N` as an argument.
2. **The level at which equinumerosity is defined.** Recommended: the graph.
   The alternative is the map, `∃ φ : Map S T, φ.Bijective`, which waits for
   more of SET-001 and uses unique choice for symmetry.
3. **Which natural numbers.** Recommended: `N` is an argument of `HasCard`
   and `Countable`, as in `Archimedean N F`. The alternative fixes the
   reference construction `LeanNat`, as `Aim.Set` fixes the typed set; the
   statements are shorter and no longer hold for an arbitrary system.
4. **Where finite sets live.** Recommended: `Aim/SetTheory`. The alternative
   is `Aim/Cardinality/Interface/Finite.lean`, which keeps the subject in
   one folder; order theory and topology would then import from a folder
   that also holds files they cannot use.
5. **Notation.** Recommended: names only at first. `≼` and `≺` can be added
   when the statements show whether they help. `≈` would have to overload
   Lean's own.

## Not planned

- **Finiteness of a type as a typeclass.** A type `X` is finite when
  `(Set.univ : Set X).Finite`. Nothing here needs instance inference.
- **Finite sets as lists or other data.** `Aim/MetaLanguage/Collections`
  holds lists and multisets for the metalanguage. A finite set here is a set
  with a property, and no algorithm enumerates it.
- **Cardinal numbers before a consumer.** The table under layer 4 states
  every comparison without them. Their place is recorded (ORD-001); writing
  them still waits for a consumer or the user's instruction.
