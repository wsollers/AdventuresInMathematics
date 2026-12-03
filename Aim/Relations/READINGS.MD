# Adventures in Mathematics — Relations Reading Guide

The sources for pairs, the product of two sets, relations, and the calculus
of relations. The set-theory guide,
[Aim/SetTheory/READINGS.MD](../SetTheory/READINGS.MD), shares the first three
books.

Page, section and theorem numbers are the printed ones. Every entry below
was read on the page on 1 December 2026, except an entry marked **verify**,
which has not been checked against the page and must be settled there before
it is cited in notes.

## Bibliography

| Source | Used for | Lean |
|---|---|---|
| Feferman — *The Number Systems: Foundations of Algebra and Analysis* | The order of the definitions: pair, product, relation, domain, range, function | `Aim/SetTheory/Interface/Pair.lean`, `Aim/SetTheory/Interface/OrderedPairInterface.lean` with its two constructions, `Aim/SetTheory/Interface/Product.lean`, `Aim/Relations/` |
| Enderton — *Elements of Set Theory* | The Kuratowski pair and its theorem; relations and functions as sets of pairs; inverse, composition, restriction, image | the same files |
| Jech — *Set Theory*, 3rd edition | The same definitions stated in a few lines, from the axioms | the same files |
| Suppes — *Axiomatic Set Theory* (Van Nostrand, 1960; Dover reprint, 1972) | Not in the library, so nothing is page-checked (**verify**). Ordered pairs and the product from the axioms; a chapter on relations and functions | the same files; the later stages of `Aim/Relations/`; `Aim/Functions` when it starts |
| Tarski — *Introduction to Logic and to the Methodology of the Deductive Sciences*, 4th edition | The theory of relations as a part of logic: kinds of relations, the algebra of relations | `Aim/Relations/`, later stages |
| Givant — *Introduction to Relation Algebras* (Springer, 2017) | The calculus of relations: the operations on relations and their laws; relation algebras | `Aim/Relations/`, later stages |

Also in the library, not yet read (**verify** each before citing):

- Suppes — *Introduction to Logic*, part II, "Elementary intuitive set
  theory": chapter 9, "Sets", from p. 177; chapter 10, "Relations",
  from p. 208; chapter 11, "Functions", from p. 229. The chapter titles
  and pages are from the table of contents; the chapters were not read.
- Hrbacek and Jech — *Introduction to Set Theory*, 3rd edition, chapter 2,
  "Relations".
- Andréka, Givant and others — *On Tarski's Axiomatic Foundations of the
  Calculus of Relations*. The library holds it under two entries, one by
  Andréka and one by Givant.
- Maddux — *The Origin of Relation Algebras in the Development and
  Axiomatization of the Calculus of Relations*.

Not in the library: Suppes, *Axiomatic Set Theory*, which is in the
bibliography above; Tarski's 1941 paper *On the Calculus of Relations*; and
Tarski and Givant, *A Formalization of Set Theory without Variables*.

## What each source is used for

**Feferman, *The Number Systems*, §2.3, "Relations and functions".** The
project follows its order.

- The ordered pair `(a, b)` is a primitive notion with one law, (2:3-5),
  p. 37.
- The product `A × B`, (2:3-8) and (2:3-9), p. 38. Monotone in both sets,
  (2:3-14), p. 40.
- A relation between elements of `A` and elements of `B` is a subset of
  `A × B`, p. 39.
- Domain and range, (2:3-15) and (2:3-16), p. 40. A set of ordered pairs
  lies in the product of its domain and range, (2:3-17); a subset of `A × B`
  has its domain in `A` and its range in `B`, (2:3-18), p. 40.
- Ordered triples are `((a, b), c)`, (2:3-24), p. 42.
- A relation is a function when no first term has two second terms,
  (2:3-32) and (2:3-33), p. 47.
- Exercise Group 2.3, exercise 1, p. 53: (a) equal unordered pairs;
  (b) the Kuratowski pair obeys (2:3-5).

**Enderton, *Elements of Set Theory*, chapter 3, "Relations and
functions".** The fullest account of the same ground, with every definition
justified from the axioms.

- "Ordered pairs", pp. 35–38. Two definitions that fail, Wiener's
  definition, and Kuratowski's `⟨x, y⟩ = { {x}, {x, y} }`, p. 36.
  Theorem 3A, p. 36: `⟨u, v⟩ = ⟨x, y⟩` iff `u = x` and `v = y`, with proof.
  The Cartesian product `A × B`, p. 37. Lemma 3B, p. 37.
- "Relations", pp. 39–40. A relation is a set of ordered pairs, with no
  further restriction, p. 40. `dom R`, `ran R` and `fld R`, p. 40.
- "n-ary relations", pp. 41–42. Ordered triples and quadruples nest to the
  left; an n-ary relation on `A`, p. 42.
- "Functions", pp. 42–53. A function is a relation with one `y` for each
  `x` in its domain, p. 42. Inverse, composition, restriction and image,
  defined for arbitrary sets, p. 44.
- "Equivalence relations", from p. 55, and "Ordering relations", from
  p. 62 (**verify** the contents; only the section titles and pages were
  read).

**Jech, *Set Theory*, 3rd edition, chapter 1, "Axioms of set theory".** The
same definitions in three pages, each one sentence. Use it as the checklist.

- Pairing and the pair `{a, b}`, pp. 6–7. The singleton is `{a} = {a, a}`,
  p. 7.
- The ordered pair must satisfy (1.1), p. 7; the definition is
  `(a, b) = { {a}, {a, b} }`, and (1.1) is Exercise 1.1. Ordered triples are
  `((a, b), c)`, p. 7.
- The product `X × Y`, (1.6), p. 10. An n-ary relation is a set of
  n-tuples; `dom(R)`, `ran(R)` and `field(R)`, p. 10.
- A binary relation `f` is a function if `(x, y) ∈ f` and `(x, z) ∈ f`
  imply `y = z`; function from `X` to `Y`, onto, one-to-one, restriction,
  extension, composition, image and inverse image, p. 11.

**Suppes, *Axiomatic Set Theory*.** Zermelo–Fraenkel set theory developed
from the axioms, with each definition written as a formal definition. The
book is not in the library. Everything in this entry is from memory of the
book and none of it was read on the page (**verify** all of it, and add the
page numbers, when the book is at hand).

- Chapter 2, "General developments": the axioms one at a time. The
  pairing axiom with ordered pairs, defined as Kuratowski's; the
  Cartesian product of two sets (**verify** the section numbers).
- Chapter 3, "Relations and functions". §3.1, operations on binary
  relations: a relation is a set of ordered pairs; domain, range and
  field; converse; relative product; restriction; the image of a set.
  §3.2, ordering relations. §3.3, equivalence relations and partitions.
  §3.4, functions: a function is a relation with one second term for each
  first term (**verify** the section titles and the notation).
- Chapter 4, equipollence, finite sets and cardinal numbers, is the
  reading for [architecture/cardinality.md](../../architecture/cardinality.md),
  not for this folder (**verify**).

Its notation is not entered in the table of differences below until it is
checked on the page.

**Tarski, *Introduction to Logic*, chapter V, "On the theory of
relations".** Relations as a part of logic, tied to sentential functions
with two free variables. That is the form Lean uses: a two-place predicate.

- §27, pp. 81–83. `x R y`; predecessors and successors; the domain and the
  counter-domain of a relation, p. 82.
- §28, "The algebra of relations", pp. 84–86. Union, intersection and
  complement of relations, p. 85. The identity and diversity relations,
  p. 85. The relative product `R | S` and the converse, p. 86.
- §29, "Several kinds of relations", p. 87; §30, reflexive, symmetric and
  transitive relations, p. 88; §31, ordering relations, p. 90; §32,
  "Many-one relations or functions", p. 91; §33, one-one relations, p. 96;
  §34, many-place relations and operations, p. 98 (**verify** the contents
  of §29 to §34; only the section titles and pages were read).

**Givant, *Introduction to Relation Algebras*.** The calculus of relations
as algebra: the operations, then the laws that hold between them, then the
abstract algebras that satisfy those laws.

- §1.1, "Binary relations", pp. 1–4. A relation on a set `U` is a subset
  of `U × U`, p. 1. Equality and inclusion of relations; the empty,
  universal, identity and diversity relations, p. 2.
- §1.2, "Operations on relations", pp. 5–9. Complement, difference,
  symmetric difference, composition `R | S`, the relational sum `R † S`
  and the converse `R⁻¹`, p. 6.
- §1.3, "Relational laws", from p. 10 (**verify** the laws).
- §1.7, "Historical remarks", p. 27.
- Chapter 2, §2.1, "Fundamental notions and axioms", from p. 36: a
  relation algebra and its axioms (R1) to (R10) (**verify** the axioms;
  only p. 37 was read).

## Where the sources differ

| Point | Feferman | Enderton | Jech | Tarski, Givant | Lean |
|---|---|---|---|---|---|
| Ordered pair | primitive, `(a, b)` | Kuratowski, `⟨x, y⟩` | Kuratowski, `(a, b)` | assumed | `(a, b)` of the type `X × Y`; `Set.kuratowskiPair a b` is a second construction of the same contract |
| Triple | `((a, b), c)` | `⟨⟨x, y⟩, z⟩` | `((a, b), c)` | | Lean nests to the right: `(a, (b, c))` |
| Relation | a subset of `A × B` | any set of ordered pairs | a set of n-tuples | on one set `U` | `Relation X Y`: two types, which may differ |
| Domain, range | `𝔇(W)`, `ℜ(W)` | `dom R`, `ran R` | `dom(R)`, `ran(R)` | domain, counter-domain | `R.domain`, `R.range` |
| Field | | `fld R` | `field(R)` | | not defined |
| Converse | converse | inverse, `F⁻¹` | `f⁻¹`, for a one-to-one function only | converse; Givant `R⁻¹` | `R.converse` (planned) |
| Composition | `F; G` | `F ∘ G` | `f ∘ g` | relative product `R \| S` | `Q.comp R` (planned) |

The order of composition differs, and this is the point most likely to
cause an error when a law is copied.

- Enderton's `F ∘ G` applies `G` first: `u (F ∘ G) v` iff `u G t` and
  `t F v` for some `t` (p. 44). Jech's `f ∘ g` is the same (p. 11).
- Givant's `R | S` applies `R` first: `(α, γ) ∈ R` and `(γ, β) ∈ S` for
  some `γ` (p. 6). Tarski's relative product is the same (p. 86), and so is
  Feferman's `F; G`, for which `(F; G)(x) = G(F(x))` (p. 53).
- The design's `Q.comp R` applies `R` first, as `∘` does, so it is
  Enderton's `Q ∘ R`, Givant's `R | Q` and Feferman's `R; Q`.

## Reading order

1. Feferman, §2.3, pp. 36–47, with Exercise Group 2.3, exercise 1: the
   definitions in the order the Lean files take them.
2. Enderton, chapter 3, pp. 35–44: the Kuratowski pair with the proof of
   Theorem 3A, then relations and functions.
3. Jech, chapter 1, pp. 6–11: the same definitions as a checklist.
   Suppes, chapters 2 and 3, beside Enderton, once the book is at hand:
   his chapter 3 goes further into orderings, equivalence relations and
   functions than the stages written so far.
4. Tarski, chapter V, §27 and §28: relations as predicates, and the first
   look at the algebra of relations.
5. Givant, chapter 1: the calculus of relations, when converse and
   composition are written.

## Proof sequence

Statements are learner proof stubs.

1. `Aim/SetTheory/Theorems/Pair.lean`: `mem_pair_iff`, `pair_comm`,
   `pair_eq_pair_iff` (Feferman, exercise 1(a), p. 53). Then
   `Aim/SetTheory/Constructions/LeanPair/LeanPair.lean`:
   `orderedPair_eq_iff` (Feferman (2:3-5), p. 37). Then
   `Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean`:
   `mem_kuratowskiPair_iff`, `kuratowskiPair_eq_iff` (Feferman, exercise
   1(b), p. 53; Enderton, Theorem 3A, p. 36; Jech, Exercise 1.1).
2. `Aim/SetTheory/Theorems/Product.lean`: `mem_prod_iff` (Feferman
   (2:3-8), p. 38) and `prod_mono` (Feferman (2:3-14), p. 40).
3. `Aim/Relations/Theorems/Relation.lean`: `mem_domain_iff` and
   `mem_range_iff` (Feferman (2:3-15) and (2:3-16), p. 40; Enderton,
   p. 40; Jech, p. 10), `subset_domain_prod_range` (Feferman (2:3-17)),
   and `subset_prod_iff` (Feferman (2:3-18) and its converse).

4. `Aim/Functions/Theorems/Graph.lean`, with the definitions in
   `Aim/Relations/Interface/FunctionGraph.lean` and
   `Aim/Functions/Interface/Function.lean`: `mem_graph_iff`,
   `graph_singleValued`, `graph_total`, `graph_injective`,
   `Relation.exists_graph_eq` and `Relation.total_and_singleValued_iff`
   (Feferman (2:3-32) and (2:3-33), p. 47; Enderton, p. 42; Jech, p. 11).

Steps 1 and 2 do not depend on one another. Step 3 needs step 2. Step 4
needs none of the first three.

The design, the planned files and the stage order are in
[architecture/relations-functions-maps.md](../../architecture/relations-functions-maps.md).
