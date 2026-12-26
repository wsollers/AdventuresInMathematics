# Adventures in Mathematics — Relations Reading Guide

The sources for pairs, the product of two sets, relations, and the calculus
of relations. The set-theory guide,
[Aim/SetTheory/READINGS.MD](../SetTheory/READINGS.MD), shares the first three
books.

Page numbers refer to the printed text unless marked PDF. An entry marked
**verify** still needs to be checked against the page before it is cited
in notes.

## Before functions — relations as elements and operands

Read these selections in Steven Givant, *Introduction to Relation Algebras*,
vol. 1 (2017). The library filename is
[Introduction to Relational Algebras - Givant.pdf](https://drive.google.com/file/d/12q59Nmc0etafrAk7S9YdXnrajNt7fpu9/view?usp=drivesdk).
PDF pages count from the first page of this file.

| Reading | Printed pages | PDF pages | Question to take to Lean |
| --- | --- | --- | --- |
| §1.1, inclusion and the four natural relations | 2 | 33 | When is the pair `(R, S)` an element of the inclusion relation? |
| §1.2, Boolean operations, relative product and converse | 5–7 | 36–38 | Why is Givant's `R \| S` written `S.comp R` here? |
| §1.3, relational laws | 10–11 | 41–42 | Which laws make composition a monoid and converse an involution that reverses composition? |
| §1.4, properties expressed by inclusions | 13–14 | 44–45 | Compare the elementwise tests for equivalences and partial orders with the graph equations. |
| Exercise 1.13 | 31 | 62 | How does the equation for symmetry and transitivity change when we require reflexivity too? |
| §2.1, Definition 2.1 and the monoid with involution | 36, 40 | 67, 71 | Which entries of the full relation algebra tuple can be recovered from the five primitive operations and constants? |

For Tarski's axioms in one place, read only §2, Definition 1, printed and
PDF pp. 3–4 of Andréka, Givant, Jipsen and Németi,
[*On Tarski’s Axiomatic Foundations of the Calculus of Relations*](https://drive.google.com/file/d/1M_-EvSDPSQL5K6Bu1Mwty1lDNOZ1IpMi/view?usp=drivesdk).
The library filename is `On Tarskis Axiomatic Foundation of the Calculus of Relations - Givant.pdf`.
The paper and Givant's Definition 2.1 use the same labels R1–R10.

The [comparison exercises](Relation/Theorems/RelationsOnRelations.lean)
use relations as elements. The [algebra exercises](Relation/Theorems/RelationAlgebra.lean)
use them as operands. In R10, first follow the converse of R, then
the complement of the composite. The resulting relation lies in the
complement of S. This explains the order of the arguments to `Graph.comp`.

## Bibliography

| Source | Used for | Lean |
|---|---|---|
| Feferman — *The Number Systems: Foundations of Algebra and Analysis* | The order of the definitions: pair, product, relation, domain, range, function | `Aim/SetTheory/Pair.lean`, `Aim/SetTheory/OrderedPairInterface.lean` with its two constructions, `Aim/SetTheory/Product.lean`, `Aim/Relations/` |
| Enderton — *Elements of Set Theory* | The Kuratowski pair and its theorem; relations and functions as sets of pairs; inverse, composition, restriction, image | the same files |
| Jech — *Set Theory*, 3rd edition | The same definitions stated in a few lines, from the axioms | the same files |
| Suppes — *Axiomatic Set Theory* (Van Nostrand, 1960; Dover reprint, 1972) | Not in the library. Pages 60–66 and 69 were read on 9 December 2026 from a transcription of the user's photographs; everything else is not page-checked (**verify**). Ordered pairs and the product from the axioms; a chapter on relations and functions | the same files; the later stages of `Aim/Relations/`; `Aim/Relations/Functions` when it starts |
| Tarski — *Introduction to Logic and to the Methodology of the Deductive Sciences*, 4th edition | The theory of relations as a part of logic: kinds of relations, the algebra of relations | `Aim/Relations/`, later stages |
| Givant — *Introduction to Relation Algebras* (Springer, 2017) | Operations on relations, their laws and relation algebras | [Full algebra of relations](Relation/Interface/RelationAlgebra.lean) |
| Andréka, Givant, Jipsen and Németi — *On Tarski’s Axiomatic Foundations of the Calculus of Relations* (2016) | §2, Definition 1, axioms R1–R10 | [Algebra exercises](Relation/Theorems/RelationAlgebra.lean) |

Also in the library, not yet read (**verify** each before citing):

- Suppes — *Introduction to Logic*, part II, "Elementary intuitive set
  theory": chapter 9, "Sets", from p. 177; chapter 10, "Relations",
  from p. 208; chapter 11, "Functions", from p. 229. The chapter titles
  and pages are from the table of contents; the chapters were not read.
- Hrbacek and Jech — *Introduction to Set Theory*, 3rd edition, chapter 2,
  "Relations".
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
- **A dependency, pp. 40–41** (read 9 December 2026). Before `dom R` and
  `ran R` can be defined from the axioms, a set that already contains
  every first and second term has to exist: "The crucial fact needed now
  is that there exists a large set already containing all of the elements
  we seek", p. 40. Lemma 3D, p. 41, supplies it: if `⟨x, y⟩ ∈ A`, then `x`
  and `y` belong to `⋃⋃A`. The subset axioms then give
  `dom R = {x ∈ ⋃⋃R | ∃ y, ⟨x, y⟩ ∈ R}` and
  `ran R = {x ∈ ⋃⋃R | ∃ t, ⟨t, x⟩ ∈ R}`, p. 41. The order is forced:
  Kuratowski pair, the union taken twice, Lemma 3D, a subset axiom, then
  `dom`, `ran` and `fld`. Enderton says the same problem was met for
  `A × B` and settled there by Lemma 3B and Corollary 3C, p. 40. The typed
  `Relation.domain` and `Relation.range` do not need the lemma: the
  set-builder separates from the type. An axiomatic construction
  (SET-002) does.
- Exercises, p. 41: 6, a set `A` is a relation iff
  `A ⊆ dom A × ran A`; 7, if `R` is a relation then `fld R = ⋃⋃R`; 8, the
  domain and range of a union of a set of relations.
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
book is not in the library.

Read on the page, 9 December 2026: printed pages 60–66 and 69, from the
user's photographs, transcribed in
[notes/transcriptions/relations-and-functions-pages-60-66-69.tex](../../notes/transcriptions/relations-and-functions-pages-60-66-69.tex).
The transcription does not name the book; the user named Suppes as the
reading. Pages 67, 68 and 70 were not supplied, and pages 60 and 69 begin
or end in the middle of a sentence.

- Every operation is defined for arbitrary sets, not only for relations,
  p. 61. Each definition is followed by a theorem that gives membership,
  and its proof gets the set from the axiom schema of separation, pp. 60–62.
- Domain `𝔇A`: Definition 3 and Theorem 4 are on an earlier page, which
  was not supplied. Theorems 5 to 7, p. 60: the domain of a union is the
  union of the domains; for an intersection and a difference only an
  inclusion holds.
- Range `ℜA`, Definition 4, p. 60. Theorems 8 to 10, pp. 60–61, are the
  same three for the range.
- Field `𝔉A = 𝔇A ∪ ℜA`, Definition 5, p. 61. No theorem about it on these
  pages.
- Converse, written with a breve, Definition 6, p. 61. Theorem 11, p. 61:
  `x Ă y` iff `y A x`. Theorems 12 to 17, p. 62: the converse of any set
  is a relation; the converse of the converse of `A` is a subset of `A`,
  and equals `R` when `R` is a relation; the converse distributes over
  intersection, union and difference.
- Relative product `A/B`, Definition 7, p. 63: `x A/B y` iff `x A z` and
  `z B y` for some `z`, so `A` is applied first. Theorems 18 to 27,
  pp. 63–64: it is a relation; `0/A = 0`; its domain lies in the domain of
  `A`; it is monotone; it distributes over union, and over intersection
  and difference up to an inclusion; the converse reverses it (Theorem
  26); it is associative (Theorem 27).
- Restriction `R|A = R ∩ (A × ℜR)`, Definition 8, p. 64. Theorems 28 to
  33, pp. 64–65.
- Image `R″A = ℜ(R|A)`, Definition 9, p. 65. Theorems 34 to 41, pp. 65–66:
  membership; the image of a union is the union of the images; for an
  intersection and a difference only an inclusion holds, with a
  counterexample for each; the image is monotone; `R″A = 0` iff
  `𝔇R ∩ A = 0`; `𝔇R ∩ A ⊆ R̆″(R″A)`; `(R″A) ∩ B ⊆ R″(A ∩ R̆″B)`.
- Kinds of relations, p. 69, which opens a later section (it calls the
  section of the operations "the previous section"). Definitions 10 to
  17: reflexive, irreflexive, symmetric, asymmetric, antisymmetric,
  transitive, connected and strongly connected, each "in `A`". Connected
  in `A` is `x R y` or `y R x` for all distinct `x`, `y` in `A`; strongly
  connected drops "distinct". Definition 18: the same eight words with no
  set mean "in `𝔉R`". The identity relation on a set `A` is introduced at
  the foot of the page; its definition is on p. 70.
- Notation on these pages: `0` for the empty set, `∼` for the difference
  of two sets, `&` for "and", `x A y` for `⟨x, y⟩ ∈ A`.

Not read on the page (**verify**, and add the page numbers, when the pages
are at hand):

- Chapter 2, "General developments": the axioms one at a time. The
  pairing axiom with ordered pairs, defined as Kuratowski's; the
  Cartesian product of two sets (**verify** the section numbers). The
  pages above cite Definition Schema 11 and Theorems 20, 47 and 50 of
  Chapter 2.
- Chapter 3, "Relations and functions": the chapter and section numbers
  and titles. From memory: §3.1, operations on binary relations; §3.2,
  ordering relations; §3.3, equivalence relations and partitions; §3.4,
  functions: a function is a relation with one second term for each first
  term (**verify**). The definition of a relation, and Definitions 1 to 3
  with Theorems 1 to 4, are on pages before 60.
- Chapter 4, equipollence, finite sets and cardinal numbers, is the
  reading for [architecture/cardinality.md](../../architecture/cardinality.md),
  not for this folder (**verify**).

Its notation for the pages read is in the table of differences below.

**Tarski, *Introduction to Logic*, chapter V, "On the theory of
relations".** Relations as a part of logic, tied to sentential functions
with two free variables. That is the form Lean uses: a two-place predicate.

- §27, pp. 81–83. `x R y`; predecessors and successors; the domain and the
  counter-domain of a relation, p. 82.
- §28, "The algebra of relations", pp. 84–86. Union, intersection and
  complement of relations, p. 85. The identity and diversity relations,
  p. 85. The relative product `R | S` and the converse, p. 86.
- [§29, p. 87, PDF 112](https://drive.google.com/file/d/1o98AJ7PAh5KMmiSim79q_dmaxvEVYQb9/view?usp=drivesdk).
  Reflexivity, irreflexivity, symmetry, asymmetry, transitivity and
  connectedness in a class. Connectedness compares distinct elements.
- §30, pp. 88–89, PDF 113–114. Equivalence relations and the inclusion of
  identity in every equivalence on the given class.
- §31, pp. 90–91, PDF 115–116. An ordering relation is asymmetric, transitive
  and connected. This is the [strict total order](Relation/Interface/Properties.lean).
- §§32–34, pp. 91, 96 and 98. Many-one relations or functions, one-one
  relations, many-place relations and operations (**verify** these sections).

**Givant, *Introduction to Relation Algebras*.** The calculus of relations
as algebra: the operations, then the laws that hold between them, then the
abstract algebras that satisfy those laws.

Read on the page, 9 December 2026, on the pages the user chose: p. 2,
pp. 5–16, and the exercises on pp. 28–34. Sections 1.5 and 1.6, on Boolean
matrices (pp. 16–27), are not part of the reading. Every relation in this
chapter is on one set `U`.

- §1.1, "Binary relations", pp. 1–4. A relation on a set `U` is a subset
  of `U × U`, p. 1. On p. 2:
  - Equality: `R = S` when they contain the same pairs.
  - Inclusion, `R ⊆ S`, and proper inclusion, `R ⊂ S`: included and not
    equal.
  - The four natural relations on `U`: the empty relation `∅`, the
    universal relation `U × U`, the identity relation `id_U` (the pairs of
    equal elements) and the diversity relation `di_U` (the pairs of
    unequal elements).
- §1.2, "Operations on relations", pp. 5–10.
  - An operation of rank `n` on a set, p. 5.
  - The Boolean operations: union and intersection, pp. 5–6; the
    complement `∼R`, taken in `U × U`; the difference `R ∼ S`; the
    symmetric difference, p. 6.
  - The Peircean operations, p. 6. Composition `R | S`. The relational sum
    `R † S`: the pairs `(α, β)` such that for every `γ`, `(α, γ) ∈ R` or
    `(γ, β) ∈ S`. The converse `R⁻¹`.
  - `R | S = S ∘ R`, p. 7.
  - Composition as a picture, pp. 8–9: raise each relation to a cylinder
    in three dimensions, intersect the two cylinders, and project the
    intersection onto a plane.
  - Which operation is done first when parentheses are left out, pp. 9–10.
  - What is definable from what, p. 10: intersection and difference from
    union and complement; `R † S = ∼(∼R | ∼S)`; and `∅`, `U × U` and
    `di_U` from `id_U`. The primitive notions are union, complement,
    composition, converse and the identity relation.
- §1.3, "Relational laws", pp. 10–12.
  - The associative laws for `|` and for `†`, p. 10.
  - The identity laws, p. 10: `R | id_U = R = id_U | R` and
    `R † di_U = R = di_U † R`.
  - The involution laws, p. 10: `(R⁻¹)⁻¹ = R` and
    `(R | S)⁻¹ = S⁻¹ | R⁻¹`. The second is proved on p. 11.
  - The distributive laws, p. 11: composition over union, on each side;
    relational sum over intersection, on each side; converse over union
    and over intersection.
  - The De Morgan–Tarski laws, p. 11: `(R | S) ∩ T = ∅` iff
    `(R⁻¹ | T) ∩ S = ∅` iff `(T | S⁻¹) ∩ R = ∅`. The first equivalence is
    proved on pp. 11–12.
  - Four inequalities, p. 12: `id_U ⊆ R † ∼(R⁻¹)`,
    `R | ∼(R⁻¹) ⊆ di_U`, `(R † S) | T ⊆ R † (S | T)` and
    `R | (S † T) ⊆ (R | S) † T`. The first is proved.
  - `R ⊆ S` iff `R ∪ S = S`, so an inequality is an equation, p. 12.
- §1.4, "Relational properties", pp. 12–16. Each property of a relation is
  written as an inclusion or an equation between relations, with no
  mention of elements.
  - Reflexive: `id_U ⊆ R`. Symmetric: `R⁻¹ ⊆ R`. Transitive:
    `R | R ⊆ R`, p. 13.
  - An equivalence relation: `id_U ∪ R⁻¹ ∪ (R | R) ⊆ R`, or
    `id_U ∪ (R | R⁻¹) = R`, p. 13.
  - Antisymmetric: `R ∩ R⁻¹ ⊆ id_U`. A partial order, as one equation,
    pp. 13–14, PDF 44–45. See the [algebraic tests](Relation/Theorems/Properties.lean).
  - A function: `R⁻¹ | R ⊆ id_U`. A one-to-one function:
    `R | R⁻¹ ⊆ id_U`, p. 14.
  - The domain is all of `U` iff `R | (U × U) = U × U`; the range is all
    of `U` iff `(U × U) | R = U × U`, p. 14.
  - The domain and the range as relations: `(R | (U × U)) ∩ id_U` and
    `((U × U) | R) ∩ id_U`, pp. 14–15.
  - Conjugated quasi-projections, p. 15: two functions `R` and `S` on `U`
    such that for all `α` and `β` some `γ` has `(γ, α) ∈ R` and
    `(γ, β) ∈ S`. With `γ` read as a code for the pair `(α, β)`, they are
    the left and right projections. The equation is `R⁻¹ | S = U × U`.
  - Which properties can be written this way, pp. 15–16.
- §1.7, "Historical remarks", pp. 27–28.
- Exercises, pp. 28–34. Those that state a theorem:
  - 1.6: the relational sum of two finite relations on an infinite set is
    empty. 1.7: the same for two bounded relations on the real numbers.
  - 1.10: the definability laws of p. 10. 1.11: the laws of §1.3.
    1.12: the four inequalities of p. 12.
  - 1.13: `R` is symmetric and transitive iff `R | R⁻¹ = R`; hence the
    equation for an equivalence relation.
  - 1.14 and 1.15: equations that count the classes of an equivalence
    relation, and the elements of a class.
  - 1.16: if `R` is symmetric and transitive, so is `∼R | ∼R`.
  - 1.17: if `R = S | (U × U)` then `R | R = R`.
  - 1.18: `R` is a function iff `(R | di_U) † ∅ = ∅`.
  - 1.19: the composite of two functions is a function.
  - 1.1 to 1.5, 1.8 and 1.9 ask for a picture or a description. 1.20 to
    1.30 are on Boolean matrices, §1.5 and §1.6.
- Chapter 2, §2.1, "Fundamental notions and axioms". Definition 2.1,
  p. 36 (PDF 67), gives R1–R10. The paragraph on p. 40 (PDF 71)
  identifies the monoid with involution given by R4–R7.

**The projections `π_x` and `π_y`** (added to the reading by the user,
9 December 2026). `π_x` sends a pair `(x, y)` to `x` and `π_y` sends it to
`y`. In Lean they are `Prod.fst` and `Prod.snd`.

- Halmos, *Naive Set Theory*, §7, p. 27 (read 9 December 2026): the
  domain and the range of a set `R` of ordered pairs are the projections
  of `R` onto the first and the second coordinates. He says the
  projections were introduced in §6; that page was not read (**verify**).
- Givant, pp. 8–9: the composite `R | S` is the projection onto a plane
  of the intersection of two cylinders. Givant, p. 15: the conjugated
  quasi-projections above.
- Bourbaki, *Theory of Sets*, writes `pr₁ z` and `pr₂ z` (**verify**; seen
  only in a search result, p. 73).
- The design states the link as `R.domain = image Prod.fst R` and
  `R.range = image Prod.snd R`. Both use the image of a set under a
  function, which belongs to the function reading and is not written.

## Where the sources differ

The Suppes column covers pp. 60–66 and 69 only.

| Point | Feferman | Enderton | Jech | Suppes | Tarski, Givant | Lean |
|---|---|---|---|---|---|---|
| Ordered pair | primitive, `(a, b)` | Kuratowski, `⟨x, y⟩` | Kuratowski, `(a, b)` | `⟨x, y⟩`; defined before p. 60 | assumed | `(a, b)` of the type `X × Y`; `Set.kuratowskiPair a b` is a second construction of the same contract |
| Triple | `((a, b), c)` | `⟨⟨x, y⟩, z⟩` | `((a, b), c)` | | | Lean nests to the right: `(a, (b, c))` |
| Relation | a subset of `A × B` | any set of ordered pairs | a set of n-tuples | a set of ordered pairs; defined before p. 60 | on one set `U` | `Relation X Y`: two types, which may differ |
| Domain, range | `𝔇(W)`, `ℜ(W)` | `dom R`, `ran R` | `dom(R)`, `ran(R)` | `𝔇A`, `ℜA` | domain, counter-domain | `R.domain`, `R.range` |
| Field | | `fld R` | `field(R)` | `𝔉A` | | not defined |
| Converse | converse | inverse, `F⁻¹` | `f⁻¹`, for a one-to-one function only | converse, a breve over the letter | converse; Givant `R⁻¹` | `R.inverse` |
| Composition | `F; G` | `F ∘ G` | `f ∘ g` | relative product `A/B` | relative product `R \| S` | `Q.comp R` (planned) |
| Restriction | | | | `R\|A` | | `R.restrictDomain A` (planned) |
| Image of a set | | | | `R″A` | | `R.image A` |
| Empty set, difference | | | | `0`, `A ∼ B` | Givant `∅`, `R ∼ S` | `∅`, `A \ B` |
| Complement | | | | | Givant `∼R`, taken in `U × U` | `Rᶜ`, taken in the type `X × Y` |
| Proper inclusion | | | | | Givant `R ⊂ S` | not defined |
| Universal relation | | | | | Givant `U × U` | `Set.univ`, or `A ×ˢ A` on a set `A` |
| Identity, diversity | | | | identity on `A`, p. 69; defined on p. 70 | Givant `id_U`, `di_U` | `Relation.id A` for identity. Diversity has no separate name. |
| Relational sum | | | | | Givant `R † S` | not in the design |
| Projections | | | | | | `Prod.fst`, `Prod.snd` |

The order of composition differs, and this is the point most likely to
cause an error when a law is copied.

- Enderton's `F ∘ G` applies `G` first: `u (F ∘ G) v` iff `u G t` and
  `t F v` for some `t` (p. 44). Jech's `f ∘ g` is the same (p. 11).
- Givant's `R | S` applies `R` first: `(α, γ) ∈ R` and `(γ, β) ∈ S` for
  some `γ` (p. 6). Tarski's relative product is the same (p. 86), and so is
  Feferman's `F; G`, for which `(F; G)(x) = G(F(x))` (p. 53). Suppes's
  relative product `A/B` also applies `A` first (Definition 7, p. 63).
- The design's `Q.comp R` applies `R` first, as `∘` does, so it is
  Enderton's `Q ∘ R`, Givant's `R | Q`, Feferman's `R; Q` and Suppes's
  `R/Q`. Suppes's Theorem 26, that the converse of `A/B` is `B̆/Ă`, reads
  `(B.comp A).inverse = A.inverse.comp B.inverse`. It is Givant's
  second involution law, `(R | S)⁻¹ = S⁻¹ | R⁻¹` (p. 10).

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
5. Givant, chapter 1: the calculus of relations. The user's selection of
   9 December 2026 is p. 2, pp. 5–16 and the exercises on pp. 28–34, with
   the projections `π_x` and `π_y` added. Equivalence relations, classes
   and partitions are left for another day.

## Ranking order

Made on 9 December 2026 at the user's request. It ranks what was read in
Suppes (pp. 60–66 and 69), in Givant (p. 2, pp. 5–16 and pp. 28–34), and
the projections. It is an order and not authorization: nothing below is
written until the user says so, and a rank starts when the ranks it needs
are proved.

Three rules, applied in this order:

1. What is already stated is proved first.
2. A statement comes after everything it needs.
3. Among the statements that are ready, those that measure theory and
   topology use come first: images, preimages, projections, composition.
   The laws that belong only to relation algebra come last.

Givant's `R | S` and Suppes's `A/B` are written as the books write them.
In the design each is `S.comp R` and `B.comp A`.

| Rank | Group | New definition | Statements | Needs |
|---|---|---|---|---|
| 1 | Converse, already stated | none | `mem_inverse_iff` (Suppes 11); `inverse_inverse` (Suppes 13 and 14; Givant's first involution law, p. 10) | nothing |
| 2 | Domain and range against union, intersection, difference | none | Suppes 5 to 10 | nothing |
| 3 | Converse against union, intersection, difference | none | Suppes 15 to 17; Givant p. 11 | rank 1 |
| 4 | Image of a set under a relation | `R.image A` | Suppes 34 to 39; then Suppes 40 and 41, which use the converse | rank 1 for 40 and 41 |
| 5 | Projections `π_x`, `π_y` | none: `graph Prod.fst` and `graph Prod.snd` | the domain of `R` is the image of `R` under `π_x`; the range is its image under `π_y`; the domain of `A ×ˢ B` is `A` when `B` is not empty (Halmos p. 27) | rank 4 |
| 6 | Composition | `Q.comp R` | Suppes 18 and 20 to 27; Givant pp. 10–11: associative, second involution, distributive over union on each side | rank 1 for Suppes 26 |
| 7 | Identity relation | `Relation.id A` | Givant's identity laws, p. 10 | rank 6 |
| 8 | Restriction | `R.restrictDomain A` | Suppes 28 to 33; Suppes's Definition 9, `R″A = ℜ(R\|A)`, as a theorem | ranks 4 and 6 |
| 9 | Kinds of relations | reflexive, irreflexive, symmetric, asymmetric, antisymmetric, transitive, strongly connected (Suppes's Definitions 10 to 15 and 17) | Givant's inclusion forms, pp. 13–14: reflexive, symmetric, transitive, antisymmetric, function, one-to-one, domain all of `U`, range all of `U`; Givant's exercises 1.13 (first half), 1.17 and 1.19 | ranks 6 and 7 |
| 10 | Not in the design | proper inclusion `⊂` (Givant p. 2); the field `𝔉A` and Suppes's Definition 18; "connected in `A`" (Suppes's Definition 16); the diversity relation (Givant p. 2) | Givant's definability laws for `∅`, `U × U` and `di_U`, exercise 1.10 (iv) to (vi) | rank 9 for Definition 18 |
| 11 | Relation algebra only | the relational sum `R † S` | its associative, identity and distributive laws; the De Morgan–Tarski laws; the four inequalities of p. 12; Givant's exercises 1.6, 1.7, 1.10 (iii), 1.12, 1.16 and 1.18 | ranks 6, 7 and 10 |
| 12 | Another day, by the user | equivalence relations, classes, partitions | the equivalence equations of Givant p. 13; exercises 1.13 (second half), 1.14 and 1.15 | rank 9 |

Why the order is this and not the books' order:

- **Rank 1.** `mem_inverse_iff` and `inverse_inverse` were stated and
  open when the order was made. The user proved both on 9 December 2026
  (`lake build Aim.Relations.Relation.Theorems.Relation` succeeds, no `sorry` in
  the file), so rank 1 is done. Two more stubs are open in
  `Aim/Relations/Relation/Theorems/FunctionGraph.lean` and one in
  `Aim/Relations/Functions/Theorems/Graph.lean`; they are function statements and
  are not ranked here.
- **Ranks 2 and 3 need no new definition.** Each is a statement about
  `domain`, `range` or `inverse` and the set operations, which exist.
- **Rank 4 is above composition.** The image needs no other new
  definition, and its laws are the ones measure theory and topology cite
  most: the image of a union, of an intersection, of a difference.
  Suppes defines the image through the restriction; the design defines it
  directly, and Suppes's definition becomes a theorem at rank 8.
- **The preimage is not a rank.** In the design `R.preimage T` is
  `R.inverse.image T`, so its laws are the laws of rank 4 applied to the
  converse. Suppes 40 and 41 are the first two statements of that kind.
- **Rank 5 does not wait for the function reading.** The design writes
  the link as `image Prod.fst R`, the image under a function, which is
  not written. At the relation level it is
  `(graph Prod.fst).image R = R.domain`: `graph` is written, and `R.image`
  is rank 4. This form was not compiled.
- **Rank 9 stops before equivalence relations.** It holds the eight kinds
  one at a time and Givant's inclusion form of each. A relation that is
  reflexive, symmetric and transitive together is rank 12.
- **Rank 11 has no consumer outside relation algebra.** The De
  Morgan–Tarski laws need only composition, the converse and
  intersection, so they could be stated after rank 6; they are last
  because nothing later in the project is known to use them.

Not ranked, because the pages were not read: the laws in the design that
none of these pages state, such as the domain and the range of a converse
and of a composite other than Suppes 21, and the image of a composite.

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
3. `Aim/Relations/Relation/Theorems/Relation.lean`: `mem_domain_iff` and
   `mem_range_iff` (Feferman (2:3-15) and (2:3-16), p. 40; Enderton,
   p. 40; Jech, p. 10), `subset_domain_prod_range` (Feferman (2:3-17)),
   and `subset_prod_iff` (Feferman (2:3-18) and its converse).

4. `Aim/Relations/Functions/Theorems/Graph.lean`, with the definitions in
   `Aim/Relations/Graph/Interface/FunctionGraph.lean` and
   `Aim/Relations/Functions/Interface/Function.lean`: `mem_graph_iff`,
   `graph_singleValued`, `graph_total`, `graph_injective`,
   `Relation.exists_graph_eq` and `Relation.total_and_singleValued_iff`
   (Feferman (2:3-32) and (2:3-33), p. 47; Enderton, p. 42; Jech, p. 11).

Steps 1 and 2 do not depend on one another. Step 3 needs step 2. Step 4
needs none of the first three.

The design, the planned files and the stage order are in
[architecture/relations-functions-maps.md](../../architecture/relations-functions-maps.md).
