# Coverage of the LRA volumes: bounds, sets and order

Made on 11 December 2026 at your request: the definitions and theorems of
Volume III's chapter on bounds and of Volume I's chapters on sets and order,
each matched against the Lean project.

**How it was made.** A script read every `definition`, `theorem`, `lemma`,
`proposition`, `corollary` and `axiom` environment reachable from each chapter's
`index.tex` (328 items, each with a label, no missing input files). The match to a
Lean name was made by reading the statement. Proof status comes from the Lean
source: "proof open" means the declaration still contains `sorry`.

**What a match means.** The Lean statement says the same thing, usually more
generally: Volume III states its bounds for subsets of the real line, the project
for a set in any ordered type. The Lean statements were not compiled against the
volumes, and the volumes' proofs were not read.

## Summary

| Chapter | Items | In the project | Partly | Missing | Not applicable |
|---|---|---|---|---|---|
| Volume III, Book I, Chapter 3: Bounds | 104 | 24 | 3 | 77 | 0 |
| Volume I, Sets: Orderings | 56 | 20 | 3 | 33 | 0 |
| Volume I, Sets: Lattices | 5 | 0 | 1 | 4 | 0 |
| Volume I, Sets: Functions and order | 25 | 0 | 0 | 25 | 0 |
| Volume I, Sets: Set theory | 91 | 41 | 5 | 24 | 21 |
| Volume I, Sets: Relations | 47 | 10 | 17 | 20 | 0 |
| **Total** | **328** | **95** | **29** | **183** | **21** |

## What the missing items need

| Needs | Missing items |
|---|---|
| Image of a set under a function (SET-001, not written) | 37 |
| Nothing new | 36 |
| Monotone functions between two orders (not agreed) | 26 |
| Set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) | 11 |
| Equivalence relations (set aside by you in SET-001) | 10 |
| A concrete example: rationals, square root of 2 or a real interval | 8 |
| Monotone functions and continuity on the real line | 8 |
| Well orders, Zorn's lemma (ORD-001, deferred) | 8 |
| Restriction, corestriction and inverse of a function (SET-001) | 8 |
| Composition and identity of relations (SET-001, not written) | 7 |
| Finite sets (CARD-001) | 6 |
| Properties of a general relation (SET-001, partly written) | 6 |
| Lattices (LAT-001, folder added 1 January 2027, nothing defined) | 4 |
| Ordered field and absolute value (both in the project) | 3 |
| The dual order (not in the project) | 3 |
| A strict order as its own structure (the project starts from ≤) | 1 |
| Product of a family of sets | 1 |

### Missing and needing nothing new

These 36 can be stated with what the project has today.


**Volume III, Book I, Chapter 3: Bounds**

- Bound
- Subset Inclusion Preserves Upper Bounds
- Subset Inclusion Preserves Lower Bounds
- Supremum Is Monotone Under Inclusion
- Infimum Is Antitone Under Inclusion
- Infimum Is Less Than or Equal to the Supremum
- Order Comparison of Suprema
- Bounded Set Has Both a Supremum and an Infimum
- Relative Bounds
- Relative Supremum and Infimum
- Ordinary Infimum in the Ambient Set Is a Relative Infimum
- Infimum Strict Lower Approximation
- Union Preserves Upper Bounds
- Union Preserves Lower Bounds
- Union Is Bounded Above Exactly When Both Pieces Are
- Union Is Bounded Below Exactly When Both Pieces Are
- Union Is Bounded Exactly When Both Pieces Are
- Subsets Preserve Upper Bounds
- Subsets Preserve Lower Bounds
- Intersections Inherit Bounds
- Differences Inherit Bounds
- Complements Inherit Ambient Bounds
- Upper Bounds Depend on the Ambient Order

**Volume I, Sets: Orderings**

- Initial Segment
- Directed Set
- Net
- Cover Relation
- Extension of a Preorder

**Volume I, Sets: Functions and order**

- Upper and Lower Set

**Volume I, Sets: Set theory**

- Proper Subset
- Subset Absorption Criteria
- Inclusion-Antitone Set Operation
- Pairwise Disjoint Family
- Cover Failure and Relative Complements
- Closed Under Set Operations
- Complement-Union-Intersection Closure Duality

## Where the Volume III bounds items go

Sorted on 11 December 2026 by the user's split: a statement that uses only
`≤` and the set operations goes in `Aim/OrderTheory/`; one that uses `+`,
`*`, `-x`, `x⁻¹` or `abs` goes in analysis. The split is his. The file
names are a proposal and are not decided. Nothing in this section is
written in Lean.

| Destination | Items |
|---|---|
| Already in `Aim/OrderTheory/` (24 stated, 3 partly) | 27 |
| New, order theory | 30 |
| New, analysis | 35 |
| Waiting | 12 |
| Total | 104 |

**New, order theory (30).**

| Group | Items | Proposed file |
|---|---|---|
| Bound (upper or lower) | 1 | `Bounds.lean` |
| A subset keeps upper and lower bounds; the supremum is monotone and the infimum antitone under inclusion | 4 | `Bounds.lean` |
| Infimum ≤ supremum; comparison of suprema (`CofinalDominates`) | 2 | `Bounds.lean` |
| A bounded nonempty set has both a supremum and an infimum; strict lower approximation of the infimum | 2 | `Completeness.lean` |
| Union, intersection, difference, relative complement | 10 | new, bounds of set operations |
| Relative bounds, relative supremum and infimum, their two theorems | 4 | the same new file |
| Pairwise maximum and minimum sets | 5 | new, beside `MinMax.lean` |
| The supremum and the infimum need not belong to the set | 2 | new, bounds of intervals: the open interval in a dense total order |

Two of the ten set-operation items repeat the two subset lemmas, so the 30
items are 28 statements.

**New, analysis (35).**

| Group | Items |
|---|---|
| Bounded if and only if `abs x ≤ M` | 1 |
| The ε forms of supremum and infimum | 2 |
| Displacement, dilation and reflection: the definition and seven statements about bounds | 8 |
| Set arithmetic: two definitions, nineteen theorems on the supremum and infimum of `A + c`, `c A`, `-A`, `A + B`, `A - B`, `abs A`, `A⁻¹`, `A B`, `A / B`, and the bounds of `A + B` | 22 |
| Two examples with intervals: the supremum depends on the ambient set; a supremum in one ambient set and none in a smaller one | 2 |

**The structure each is declared over** (the user, 11 December 2026: "The
volume 3 theorems in the project should probably be declared over an
ordered field, except those requireng completnes"). Volume III says `ℝ`.
The 35 analysis items are declared over `[OrderedField F]`. The supremum
is a hypothesis, `IsLUB A a`, and not a value `sup A`, so none of the 35
needs completeness: "the supremum of `A + B` is `a + b`" is
`IsLUB A a → IsLUB B b → IsLUB (A + B) (a + b)`. The hypotheses "nonempty
and bounded above" of the volume are there to make `sup A` exist; with
`IsLUB` as a hypothesis they are not needed. Completeness is needed only
by the statements that say a supremum exists: the two existence theorems
and "a bounded set has both", which are over `[IsOrderComplete X]` in
`Completeness.lean`, and the square root of 2 among the waiting examples.
The 30 order theory items use a weaker order than an ordered field; an
ordered field is a total order, so each applies to it as stated. They are
declared over that weaker order (the user, 11 December 2026: "Bare
order").

**Waiting (12).**

| Group | Items | Waits on |
|---|---|---|
| Increasing and decreasing images and inverse images | 8 | monotone functions and continuity |
| The rational examples (`x² < 2` and the gap) | 4 | the rationals and the square root of 2 |

**From Volume I.** Its orderings chapter has ten items on bounds: the six
definitions (upper bound, lower bound, minimal, maximal, least, greatest),
the supremum and infimum, their uniqueness, the characterisation of the
supremum and the duality of supremum and infimum. Eight are in the
project. The characterisation is in the project for a total order, which
is where it is true. The duality waits on the dual order. Volume I adds no
new bounds statement.

**Asked for by the user and in neither volume.**

- Bounds of an indexed family and of a collection: `⋃ i, F i`, `⋃₀ C` and
  the intersections. Volume III has the union of two sets only. A finite
  union being bounded needs finite sets (CARD-001).
- Bounds and extrema of the eight kinds of interval: order theory.
- Carrying a bound from one set to another (same upper bounds; the
  sandwich): order theory.
- A ball on the real line is an interval; the diameter of an interval:
  with metric spaces.
- "Bounded" in five forms: a list for TFAE-001. The interval form is
  order theory; the forms with `abs`, a ball and the metric are analysis.
- The supremum of a sequence, `IsLUB (range a) s`: analysis. `range` was
  written on 11 December 2026.

## A statement in Volume I that is false as written

`prop:sup-char` (Characterisation of Supremum, `orderings/notes/order/notes-order-sup-inf.tex`)
says, for a partially ordered set: `u = sup S` if and only if `u` is an upper bound
of `S` and every `v < u` has some `s` in `S` with `v < s`. Both directions fail in a
partial order and hold in a total order. Its proof file is still a TODO.

- Forward: four elements `a`, `b`, `v`, `t` with `a < t`, `b < t`, `v < t` and nothing
  else. `S = {a, b}` has supremum `t`, and `v < t`, but no element of `S` is above `v`.
- Backward: a chain `a₁ < a₂ < …` with two incomparable elements `t₁`, `t₂` above all
  of it. `t₁` satisfies both conditions and is not the supremum: `t₂` is an upper
  bound that is not above `t₁`.

The project's `exists_mem_gt_of_lt_isLUB` asks for a total order, which is right.
Volume III's `lem:supremum-strict-upper-approximation` is stated on the real line
and is fine. Nothing was changed in the volume.

## In the project and not in these chapters

- Intervals (`Intervals.lean`). Volume III has them in another chapter,
  `book-analysis-i/structure-of-real-line`, which was not read.
- Comparisons of two sets (`SetOrder.lean`): set below a set, Egli–Milner.
- Sets ordered by inclusion (`Inclusion.lean`): the least upper bound of a collection
  is its union, and the rest of that file.
- Closure operators and their match with closure systems (`ClosureSystem.lean`, sections 8 and 9).
- The lemmas of `Theorems/Cover.lean`, `Theorems/Powerset.lean`, `Theorems/IndexSets.lean` and most of `Theorems/Indexed.lean`.

## The list

### Volume III, Book I, Chapter 3: Bounds

Source: `lra-volume-iii, volume-iii/book-analysis-i/bounding`. 104 items: 24 in the project, 3 partly, 77 missing, 0 not applicable.


#### Bounds and Extremal Values / Upper and Lower Bounds

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Bound | missing | Needs: nothing new |
| def | Upper Bound in the Real Line | in the project | `IsUpperBound` |
| def | Lower Bound in the Real Line | in the project | `IsLowerBound` |
| def | Bounded Above | in the project | `BddAbove` |
| def | Bounded Below | in the project | `BddBelow` |
| def | Bounded Set | in the project | `Bounded` |
| prop | Bounded Set Is Equivalent to an Absolute-Value Bound | missing | Needs: ordered field and absolute value (both in the project) |

#### Bounds and Extremal Values / Suprema and Infima

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Supremum | in the project | `IsLUB` |
| def | Infimum | in the project | `IsGLB` |
| prop | Uniqueness of the Supremum | in the project | `IsLUB.unique` (proof open) |
| prop | Uniqueness of the Infimum | in the project | `IsGLB.unique` (proof open) |
| prop | Upper-Bound Property of the Supremum | in the project | `IsLUB.mem_upperBounds` (proved) |
| prop | Lower-Bound Property of the Infimum | in the project | `IsGLB.mem_lowerBounds` (proof open) |
| lem | Subset Inclusion Preserves Upper Bounds | missing | Needs: nothing new |
| lem | Subset Inclusion Preserves Lower Bounds | missing | Needs: nothing new |
| thm | Supremum Is Monotone Under Inclusion | missing | Needs: nothing new |
| thm | Infimum Is Antitone Under Inclusion | missing | Needs: nothing new |
| prop | Upper-Bound Comparison with the Supremum | partly | `IsLUB.le_of_mem_upperBounds` (proved). One direction only; the 'if and only if' is not stated |
| prop | Lower-Bound Comparison with the Infimum | partly | `IsGLB.ge_of_mem_lowerBounds` (proof open). One direction only; the 'if and only if' is not stated |
| prop | Every Element Lies Below the Supremum | in the project | `IsLUB.mem_upperBounds` (proved) |
| prop | Every Element Lies Above the Infimum | in the project | `IsGLB.mem_lowerBounds` (proof open) |
| thm | Infimum Is Less Than or Equal to the Supremum | missing | Needs: nothing new |
| prop | Supremum Need Not Belong to the Set | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| prop | Infimum Need Not Belong to the Set | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| prop | Order Comparison of Suprema | missing | Needs: nothing new. Its hypothesis is `CofinalDominates` of `SetOrder.lean` |
| thm | Least-Upper-Bound Property Implies Existence of Suprema | in the project | `IsOrderComplete`, `IsLUB.unique` (proof open) |
| thm | Greatest-Lower-Bound Property Implies Existence of Infima | in the project | `exists_isGLB` (proof open), `IsGLB.unique` (proof open) |
| cor | Bounded Set Has Both a Supremum and an Infimum | missing | Needs: nothing new |

#### Bounds and Extremal Values / Relative Bounds and Suprema

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Relative Bounds | missing | Needs: nothing new |
| def | Relative Supremum and Infimum | missing | Needs: nothing new |
| thm | Ordinary Infimum in the Ambient Set Is a Relative Infimum | missing | Needs: nothing new |
| def | Rational Square-Less-Than-Two Set in the Reals | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| thm | No Relative Supremum for the Rational Square-Less-Than-Two Set | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| thm | Relative Supremum of the Rational Square-Less-Than-Two Set in the Reals | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |

#### Bounds and Extremal Values / Maxima and Minima

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Maximum | in the project | `IsGreatest` |
| def | Minimum | in the project | `IsLeast` |
| prop | Uniqueness of the Maximum | in the project | `IsGreatest.unique` (proof open) |
| prop | Uniqueness of the Minimum | in the project | `IsLeast.unique` (proof open) |
| prop | Maximum Implies Supremum | in the project | `IsGreatest.isLUB` (proof open) |
| prop | Minimum Implies Infimum | in the project | `IsLeast.isGLB` (proof open) |
| prop | Supremum in the Set Is the Maximum | in the project | `IsLUB.isGreatest_of_mem` (proof open) |
| prop | Infimum in the Set Is the Minimum | in the project | `IsGLB.isLeast_of_mem` (proof open) |
| cor | A Set Has a Maximum If and Only If Its Supremum Belongs to the Set | partly | `IsGreatest.isLUB` (proof open), `IsLUB.isGreatest_of_mem` (proof open). Both halves are there; the 'if and only if' is not stated |

#### Bounds and Extremal Values / ε-Characterization of Supremum

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Epsilon Characterization of the Supremum | missing | Needs: ordered field and absolute value (both in the project) |
| def | Epsilon Characterization of the Infimum | missing | Needs: ordered field and absolute value (both in the project) |
| lem | Supremum Strict Upper Approximation | in the project | `exists_mem_gt_of_lt_isLUB` (proof open) |
| lem | Infimum Strict Lower Approximation | missing | Needs: nothing new |

#### Algebra of Bounds / Set Operations and Bounds

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| lem | Union Preserves Upper Bounds | missing | Needs: nothing new |
| lem | Union Preserves Lower Bounds | missing | Needs: nothing new |
| prop | Union Is Bounded Above Exactly When Both Pieces Are | missing | Needs: nothing new |
| prop | Union Is Bounded Below Exactly When Both Pieces Are | missing | Needs: nothing new |
| cor | Union Is Bounded Exactly When Both Pieces Are | missing | Needs: nothing new |
| lem | Subsets Preserve Upper Bounds | missing | Needs: nothing new |
| lem | Subsets Preserve Lower Bounds | missing | Needs: nothing new |
| cor | Intersections Inherit Bounds | missing | Needs: nothing new |
| cor | Differences Inherit Bounds | missing | Needs: nothing new |
| cor | Complements Inherit Ambient Bounds | missing | Needs: nothing new |

#### Algebra of Bounds / Lattice Operations and Bounds

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Pairwise Maximum and Minimum Sets | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of the Pairwise Maximum Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of the Pairwise Maximum Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of the Pairwise Minimum Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of the Pairwise Minimum Set | missing | Needs: image of a set under a function (SET-001, not written) |

#### Algebra of Bounds / Images, Inverse Images, and Extrema

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Increasing Image Preserves Suprema | missing | Needs: monotone functions and continuity on the real line |
| thm | Increasing Image Preserves Infima | missing | Needs: monotone functions and continuity on the real line |
| thm | Decreasing Image Sends Infimum to Supremum | missing | Needs: monotone functions and continuity on the real line |
| thm | Decreasing Image Sends Supremum to Infimum | missing | Needs: monotone functions and continuity on the real line |
| thm | Increasing Inverse Preserves Suprema | missing | Needs: monotone functions and continuity on the real line |
| thm | Increasing Inverse Preserves Infima | missing | Needs: monotone functions and continuity on the real line |
| thm | Decreasing Inverse Sends Infimum to Supremum | missing | Needs: monotone functions and continuity on the real line |
| thm | Decreasing Inverse Sends Supremum to Infimum | missing | Needs: monotone functions and continuity on the real line |

#### Algebra of Bounds / Dilation and Displacement

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Displacement, Dilation, and Reflection | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Translation Preserves Upper Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Translation Preserves Lower Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Positive Dilation Preserves Upper Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Positive Dilation Preserves Lower Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Negative Dilation Sends Lower Bounds to Upper Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Negative Dilation Sends Upper Bounds to Lower Bounds | missing | Needs: image of a set under a function (SET-001, not written) |
| cor | Reflection Swaps Upper and Lower Bounds | missing | Needs: image of a set under a function (SET-001, not written) |

#### Algebra of Bounds / Algebra of Suprema and Infima

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Set Arithmetic Images | missing | Needs: image of a set under a function (SET-001, not written) |
| def | Reciprocal Image | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Translation Invariance of the Supremum | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Translation Invariance of the Infimum | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Scalar Multiplication by a Positive Scalar | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Positive Scalar Multiplication of the Infimum | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Scalar Multiplication by a Negative Scalar | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Negative Scalar Multiplication of the Infimum | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Negation Exchanges Supremum and Infimum | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Sum Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of a Sum Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Difference Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of a Difference Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Dilation | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of the Absolute-Value Image | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Reciprocal Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of a Reciprocal Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Product Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of a Product Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Supremum of a Quotient Set | missing | Needs: image of a set under a function (SET-001, not written) |
| thm | Infimum of a Quotient Set | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Bounds for Suprema and Infima Under Set Addition | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Upper Bounds Depend on the Ambient Order | missing | Needs: nothing new. After the relative bounds are defined |
| prop | Suprema Depend on the Ambient Set | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| thm | Ambient Existence of Supremum | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |
| lem | Rational Gap Example for Suprema | missing | Needs: a concrete example: rationals, square root of 2 or a real interval |

### Volume I, Sets: Orderings

Source: `lra-volume-i, volume-i/book-sets/orderings`. 56 items: 20 in the project, 3 partly, 33 missing, 0 not applicable.


#### Order / Ordered Sets

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Ordered Set | in the project | `PartialOrder` |
| def | Partially Ordered Set | in the project | `PartialOrder` |
| def | Poset | in the project | `PartialOrder` |
| def | Toset | in the project | `TotalOrder` |
| def | Loset | in the project | `TotalOrder` |
| def | Woset | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |
| def | Strict Order | in the project | `lt_iff_le_and_ne` (proved) |
| def | Non-Strict Order Induced by a Strict Order | partly | `le_iff_lt_or_eq` (proved). The project starts from ≤; the same fact is a theorem |
| thm | Strict Order Induced by a Linear Order | partly | `lt_irrefl` (proved), `lt_trans` (proved), `lt_trichotomy` (proved). The pieces are there; there is no 'strict linear order' structure |
| thm | Linear Order Induced by a Strict Linear Order | missing | Needs: a strict order as its own structure (the project starts from ≤) |
| thm | Trichotomy for Linear Orders | in the project | `lt_trichotomy` (proved) |
| def | Comparable Elements | in the project | `Comparable` |
| def | Incomparable Elements | in the project | `Incomparable` |
| def | Totally Ordered Set | in the project | `TotalOrder` |
| def | Upper Bound | in the project | `IsUpperBound` |
| def | Lower Bound | in the project | `IsLowerBound` |
| def | Minimal Element | in the project | `IsMinimal` |
| def | Maximal Element | in the project | `IsMaximal` |
| def | Least Element | in the project | `IsLeast` |
| def | Greatest Element | in the project | `IsGreatest` |
| def | Order-Preserving Map | missing | Needs: monotone functions between two orders (not agreed) |
| def | Order-Reversing Map | missing | Needs: monotone functions between two orders (not agreed) |
| def | Order Isomorphism | missing | Needs: monotone functions between two orders (not agreed) |
| thm | Order Isomorphisms Preserve and Reflect Order | missing | Needs: monotone functions between two orders (not agreed) |
| def | Well-Ordered Set | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |
| def | Chain | in the project | `IsChain` |
| def | Antichain | in the project | `IsAntichain` |
| def | Initial Segment | missing | Needs: nothing new |
| def | Directed Set | missing | Needs: nothing new. Its folder is `Aim/OrderTheory/DirectedSets/` (ORD-009) |
| def | Net | missing | Needs: nothing new. After directed sets |

#### Order / Supremum and Infimum

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Supremum and Infimum | in the project | `IsLUB`, `IsGLB` |
| prop | Uniqueness of Supremum and Infimum | in the project | `IsLUB.unique` (proof open), `IsGLB.unique` (proof open) |
| prop | Characterisation of Supremum | partly | `exists_mem_gt_of_lt_isLUB` (proof open). The forward half, for a total order. The volume states it for a poset, where it is false: see the note under the summary |
| prop | Duality of Supremum and Infimum | missing | Needs: the dual order (not in the project) |

#### Order / Hasse Diagrams and the Duality Principle

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Cover Relation | missing | Needs: nothing new. A different notion from `Collection.Covers` |
| def | Hasse Diagram | missing | Needs: finite sets (CARD-001) |
| def | Dual Poset | missing | Needs: the dual order (not in the project) |
| prop | Duality Principle for Posets | missing | Needs: the dual order (not in the project). A statement about statements |

#### Order / Order Extensions

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Symmetric and Asymmetric Parts | missing | Needs: properties of a general relation (SET-001, partly written) |
| def | Maximal Elements and Upper Bounds | missing | Needs: properties of a general relation (SET-001, partly written) |
| def | Extension of a Preorder | missing | Needs: nothing new. `PreorderDominates` in `Preorder.lean` is half of it |
| thm | Szpilrajn Extension Theorem | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |
| cor | Complete Preorder Extension | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |
| def | Only Weak Cycles | missing | Needs: composition and identity of relations (SET-001, not written). Needs the transitive closure |
| prop | Only Weak Cycles Characterization | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |

#### Order / Induced Orders and Order Embeddings

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Induced Order | missing | Needs: monotone functions between two orders (not agreed) |
| prop | ≤_f is always a preorder | missing | Needs: monotone functions between two orders (not agreed) |
| def | f-Indistinguishable Elements | missing | Needs: monotone functions between two orders (not agreed) |
| prop | ≤_f is a partial order iff f is injective | missing | Needs: monotone functions between two orders (not agreed) |
| def | Suborder / Restriction | missing | Needs: monotone functions between two orders (not agreed) |
| def | Order Embedding | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Order embeddings are injective | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Order embedding is isomorphism onto image | missing | Needs: monotone functions between two orders (not agreed) |

#### Zorn / Zorn's Lemma and the Axiom of Choice

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Alternative Forms of the Axiom of Choice | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred). A 'following are equivalent' list: a candidate for TFAE-001 |
| thm | Zorn's Lemma | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |
| thm | Hausdorff Maximum Principle | missing | Needs: well orders, Zorn's lemma (ORD-001, deferred) |

### Volume I, Sets: Lattices

Source: `lra-volume-i, volume-i/book-sets/lattices`. 5 items: 0 in the project, 1 partly, 4 missing, 0 not applicable.


#### Lattices / Lattices

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Lattice | missing | Needs: lattices (LAT-001, nothing defined yet) |
| def | Complete Lattice | missing | Needs: lattices (LAT-001, nothing defined yet) |
| def | Distributive Lattice | missing | Needs: lattices (LAT-001, nothing defined yet) |
| def | Complement and Boolean Lattice | missing | Needs: lattices (LAT-001, nothing defined yet) |
| thm | Knaster--Tarski Fixed-Point Theorem | partly | `generatedSet`, `generatedSet_subset_step` (proved), `step_generatedSet_subset` (proved). On sets only, and the least fixed point only (IND-001) |

### Volume I, Sets: Functions and order

Source: `lra-volume-i, volume-i/book-sets/functions-and-order`. 25 items: 0 in the project, 0 partly, 25 missing, 0 not applicable.


#### Changing Domains and Codomains / Corestriction and Same-Graph Changes

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Corestriction to the Image | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |
| prop | Corestriction Is Surjective | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |
| prop | Image Factorization | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |

#### Changing Domains and Codomains / Restriction and Extension

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| prop | Domain Restriction Preserves Injectivity | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |
| prop | Enlarging Codomain Preserves Injectivity | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |

#### Restrictions and Inverses / Inverses After Restriction

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Injective Maps Are Bijections Onto Their Images | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |
| prop | Restricted Map Is Onto Its Restricted Image | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |
| prop | Injective Restriction Gives a Local Inverse | missing | Needs: restriction, corestriction and inverse of a function (SET-001) |

#### Monotone and Antitone Maps / Order-Preserving and Order-Reversing Behavior

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Strictly Monotone Map | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Constant Maps Are Monotone | missing | Needs: monotone functions between two orders (not agreed) |
| thm | Strict Monotonicity Implies Injectivity on Linear Orders | missing | Needs: monotone functions between two orders (not agreed) |

#### Monotone and Antitone Maps / Composition Rules

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Composition Rules for Monotonicity | missing | Needs: monotone functions between two orders (not agreed) |

#### Order Embeddings and Isomorphisms / Preserving Versus Reflecting Order

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Order-Reflecting Map | missing | Needs: monotone functions between two orders (not agreed) |
| def | Order Embedding, Function-Property Form | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Order Embeddings Are Injective, Revisited | missing | Needs: monotone functions between two orders (not agreed) |

#### Order Embeddings and Isomorphisms / Isomorphisms Onto Images

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Order Embedding Is Isomorphism Onto Image | missing | Needs: monotone functions between two orders (not agreed) |
| thm | Inverse of an Order Isomorphism | missing | Needs: monotone functions between two orders (not agreed) |

#### Images, Preimages, and Bounds / Upper Sets, Lower Sets, and Bounds

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Upper and Lower Set | missing | Needs: nothing new |
| def | Bounded Image | missing | Needs: image of a set under a function (SET-001, not written) |
| prop | Boundedness Is Image Boundedness | missing | Needs: image of a set under a function (SET-001, not written) |

#### Images, Preimages, and Bounds / Preimages Preserve Order Regions

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Preimages of Upper and Lower Sets | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Images of Chains Under Monotone Maps | missing | Needs: monotone functions between two orders (not agreed) |

#### Composition and Failure Modes / Property Transport

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| prop | Restriction Preserves Monotonicity | missing | Needs: monotone functions between two orders (not agreed) |
| prop | Composition of Order Embeddings | missing | Needs: monotone functions between two orders (not agreed) |

#### Composition and Failure Modes / Failure Mode Checklist

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Chapter Synthesis | missing | Needs: monotone functions between two orders (not agreed) |

### Volume I, Sets: Set theory

Source: `lra-volume-i, volume-i/book-sets/set-theory`. 91 items: 41 in the project, 5 partly, 24 missing, 21 not applicable.


#### Sets / Sets, Membership, and ZFC Axioms

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| axiom | Axiom of Extensionality | in the project | `Set.ext` (proved) |
| axiom | Axiom of Empty Set | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Pairing | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Union | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Power Set | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Infinity | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom Schema of Separation | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom Schema of Replacement | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Foundation | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| axiom | Axiom of Choice | not applicable | A ZFC axiom; `Aim.Set` is a typed set, and the ZFC construction is SET-002 (planned) |
| def | Set and Membership | in the project | `Set` |

#### Sets / Axiom-Derived Set Operations

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Existence and Uniqueness of the Empty Set | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Empty Set | in the project | `notMem_empty` (proved) |
| def | Subset | in the project | `Set.Subset` |
| def | Proper Subset | missing | Needs: nothing new. Recorded in SET-001 as not in the design; `S < T` of `Inclusion.lean` is the proper subset |
| def | Set Equality | in the project | `Set.ext` (proved) |
| thm | Extensional Equality Criteria | in the project | `Set.ext` (proved), `eq_iff_subset_and_subset` (proved) |
| thm | Subset Absorption Criteria | missing | Needs: nothing new |
| thm | Existence and Uniqueness of Pairing's Output | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| thm | Existence and Uniqueness of Union's Output | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| cor | Existence and Uniqueness of Binary Union | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Union | in the project | `Set.union` |
| thm | Existence and Uniqueness of Separation's Output | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| cor | Existence and Uniqueness of Intersection | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Intersection | in the project | `Set.inter` |
| cor | Existence and Uniqueness of Set Difference | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Set Difference | in the project | `Set.diff` |
| cor | Existence and Uniqueness of Symmetric Difference | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Symmetric Difference | in the project | `Set.symmDiff` |
| cor | Existence and Uniqueness of Relative Complement | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Complement | in the project | `Set.compl` |
| def | Cartesian Product | in the project | `Set.prod` |
| thm | Existence and Uniqueness of Power Set's Output | not applicable | An existence theorem of ZFC; in the typed layer the operation is a definition (SET-002 for the ZFC side) |
| def | Power Set | in the project | `Set.powerset` |

#### Sets / The Inclusion Order on Sets

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Inclusion-Monotone Set Operation | partly | `IsMonotoneOperator`. For an operation of one argument |
| def | Inclusion-Antitone Set Operation | missing | Needs: nothing new |
| thm | Union is Inclusion-Monotone | in the project | `union_mono` (proved) |
| thm | Intersection is Inclusion-Monotone | in the project | `inter_mono` (proved) |
| thm | Power Set is Inclusion-Monotone | in the project | `powerset_subset_powerset_iff` (proved) |
| thm | Complement is Inclusion-Antitone | in the project | `compl_subset_compl` (proved) |
| thm | Set Difference is Inclusion-Monotone in the Left Argument | in the project | `sdiff_mono` (proved) |
| thm | Set Difference is Inclusion-Antitone in the Right Argument | in the project | `sdiff_mono` (proved) |

#### Families / Indexed Families of Sets

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Indexed Family of Sets | in the project | `Family` |
| def | Indexed Union | in the project | `Set.iUnion` |
| def | Indexed Intersection | in the project | `Set.iInter` |
| def | Pairwise Disjoint Family | missing | Needs: nothing new |
| def | Cover | in the project | `Collection.Covers` |

#### Families / Arbitrary Cartesian Products

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Arbitrary Cartesian Product | missing | Needs: product of a family of sets |

#### Families / Complement Duality and De Morgan Laws

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | De Morgan's Laws | in the project | `compl_union` (proved), `compl_inter` (proved) |
| thm | De Morgan's Laws for Indexed Families | in the project | `compl_iUnion` (proof open), `compl_iInter` (proof open) |
| def | Set Duality | not applicable | A statement about expressions |
| cor | Principle of Set Duality | not applicable | A statement about statements |

#### Families / Binary and Indexed Set-Algebra Laws

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| thm | Commutativity of Union and Intersection | in the project | `union_comm` (proved), `inter_comm` (proved) |
| thm | Associativity of Union and Intersection | in the project | `union_assoc` (proved), `inter_assoc` (proved) |
| thm | Distributive Laws | in the project | `inter_union_distrib_left` (proved), `union_inter_distrib_left` (proved) |
| thm | Distributive Laws for Indexed Families | in the project | `inter_iUnion` (proof open), `union_iInter` (proof open) |
| thm | Identity and Absorption Laws | in the project | `union_empty` (proved), `inter_univ` (proved), `union_inter_self` (proved), `inter_union_self` (proved) |
| thm | Idempotency of Union and Intersection | in the project | `union_self` (proved), `inter_self` (proved) |
| thm | Complement Extreme and Complementarity Laws | in the project | `compl_empty` (proved), `compl_univ` (proved), `union_compl_self` (proof open), `inter_compl_self` (proof open) |
| thm | Involution of Complement | in the project | `compl_compl` (proved) |
| thm | Difference Laws | partly | `sdiff_eq_inter_compl` (proved), `sdiff_empty` (proved), `empty_sdiff` (proved), `sdiff_self` (proved), `sdiff_subset` (proved). Six of the ten laws; the four distributive laws of difference over union and intersection are not stated for two sets |
| thm | Symmetric Difference Laws | in the project | `symmDiff_eq_sdiff_union_sdiff` (proof open), `symmDiff_eq_union_sdiff_inter` (proof open), `symmDiff_comm` (proof open), `symmDiff_assoc` (proof open) |

#### Families / Covers, Subcovers, and the Finite Intersection Property

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Cover | in the project | `Collection.Covers` |
| def | Subcover | partly | Written out as `D ⊆ C ∧ D.Covers S`; no name |
| def | Finite Cover | missing | Needs: finite sets (CARD-001) |
| def | Open Cover | partly | Can be written out; no name |
| def | Finite Intersection Property | missing | Needs: finite sets (CARD-001) |
| thm | Cover Failure and Relative Complements | missing | Needs: nothing new |
| thm | No Finite Subcover and FIP | missing | Needs: finite sets (CARD-001) |
| prop | FIP--Cover Duality | missing | Needs: finite sets (CARD-001) |

#### Families / Generated Collections and Closure Systems

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Collection System | partly | A collection of collections is `Collection (Set X)`; no name |
| def | Closure System | in the project | `Collection.IsClosureSystem` |
| def | Generated Collection | in the project | `Collection.generate` |
| thm | Generated Collection Closure Laws | in the project | `Collection.subset_generate` (proof open), `Collection.generate_mono` (proof open), `Collection.IsClosureSystem.generate_mem` (proof open), `Collection.IsClosureSystem.generate_generate` (proof open) |

#### Families / Closure Rules for Families of Sets

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Closed Under Set Operations | missing | Needs: nothing new. The project has no named 'closed under' predicates |
| thm | Closure Rule Intersection Stability | in the project | `Collection.isClosureSystem_setOf_closed_unary` (proof open), `Collection.isClosureSystem_setOf_closed_binary` (proof open), `Collection.isClosureSystem_setOf_closed_operation` (proof open) |
| thm | Pairwise Closure Implies Finite Closure | missing | Needs: finite sets (CARD-001) |
| thm | Complement-Union-Intersection Closure Duality | missing | Needs: nothing new |

#### Families / Set Algebras

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Set Algebra | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Set Algebra Equivalent Definitions | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Set Algebra Closure Consequences | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |

#### Families / Sigma-Algebras

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Sigma-Algebra | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Sigma-Algebra Closure Consequences | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Sigma-Algebras Are Closed Under Intersection | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| def | Generated Sigma-Algebra | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Generated Sigma-Algebra Closure Laws | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |

#### Families / Topologies and Borel Generation

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Topology | in the project | `IsTopology` |
| def | Borel Sigma-Algebra | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| thm | Borel Sigma-Algebra Closure Laws | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |
| def | Metric Topology | in the project | `openBall`, `TopologicalSpace.BallOpen` |
| def | Borel Sigma-Algebra on R^n | missing | Needs: set algebras, sigma-algebras, Borel sets (not in scope in ORD-002) |

### Volume I, Sets: Relations

Source: `lra-volume-i, volume-i/book-sets/relations`. 47 items: 10 in the project, 17 partly, 20 missing, 0 not applicable.


#### Relations --- Quick Reference / Ordered Pairs and Relations

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Ordered Pair | in the project | `kuratowskiPair`, `OrderedPairInterface` |
| thm | Uniqueness of Ordered Pairs | in the project | `kuratowskiPair_eq_iff` (proof open), `orderedPair_eq_iff` (proof open) |
| def | Cartesian Product — as foundation for relations | in the project | `Set.prod` |
| def | Relation | in the project | `Relation` |
| def | Domain of a Relation | in the project | `Relation.domain` |
| def | Range of a Relation | in the project | `Relation.range` |
| def | Converse Relation | in the project | `Graph.inverse` |
| def | Identity Relation | missing | Needs: composition and identity of relations (SET-001, not written) |
| def | Composition of Relations | missing | Needs: composition and identity of relations (SET-001, not written) |
| thm | Associativity of Relation Composition | missing | Needs: composition and identity of relations (SET-001, not written) |
| thm | Identity Laws for Relation Composition | missing | Needs: composition and identity of relations (SET-001, not written) |
| def | Null Relation | partly | It is `∅`; no name |
| def | Universal Relation | partly | It is `Set.univ`; no name |
| def | Relation Inclusion | partly | A relation is a set of pairs, so this is the set operation |
| def | Relation Equality | partly | A relation is a set of pairs, so this is the set operation |
| def | Union of Relations | partly | A relation is a set of pairs, so this is the set operation |
| def | Intersection of Relations | partly | A relation is a set of pairs, so this is the set operation |
| def | Difference of Relations | partly | A relation is a set of pairs, so this is the set operation |
| def | Complement of a Relation | partly | A relation is a set of pairs, so this is the set operation |
| thm | Converse Laws for Relation Operations | partly | `inverse_inverse` (proved), `inverse_union` (proof open), `domain_inverse` (proof open). Three of the laws |
| thm | Relation Composition and Boolean Operations | missing | Needs: composition and identity of relations (SET-001, not written) |
| def | Transitive Closure | missing | Needs: composition and identity of relations (SET-001, not written). A closure system: `Collection.generate` would give it |
| def | Equivalence Closure | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | One-to-Many Relation | partly | `Relation.SingleValued`. The negation of `SingleValued` |
| def | Many-to-One Relation | missing | Needs: properties of a general relation (SET-001, partly written) |
| def | Many-to-Many Relation | missing | Needs: properties of a general relation (SET-001, partly written) |
| def | Many-Place Relation | missing | Needs: properties of a general relation (SET-001, partly written) |

#### Relations --- Quick Reference / Properties of Relations

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Reflexive Relation | partly | `IsLERefl`. For `≤` only |
| def | Irreflexive Relation | partly | `lt_irrefl` (proved). For `<` only, as a theorem |
| def | Symmetric Relation | missing | Needs: properties of a general relation (SET-001, partly written) |
| def | Antisymmetric Relation | partly | `IsLEAntisymm`. For `≤` only |
| def | Asymmetric Relation | partly | `lt_asymm` (proved). For `<` only, as a theorem |
| def | Transitive Relation | partly | `IsLETrans`. For `≤` only |
| def | Total (Connex) Relation | partly | `IsLETotal`. For `≤` only |
| def | Equivalence Relation | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | Preorder | in the project | `Preorder` |
| def | Partial Order | in the project | `PartialOrder` |
| def | Strict Partial Order | partly | `lt_irrefl` (proved), `lt_trans` (proved). The two facts are theorems about `<` |
| def | Total Order | in the project | `TotalOrder` |

#### Equivalence / Equivalence Classes and Partitions

| Kind | Item | Status | Lean name, or what it needs |
|---|---|---|---|
| def | Equivalence Class | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | Quotient Set | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | Index of an Equivalence Relation | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | Canonical Surjection | missing | Needs: equivalence relations (set aside by you in SET-001) |
| def | Partition | missing | Needs: equivalence relations (set aside by you in SET-001) |
| lem | Representative Independence Lemma | missing | Needs: equivalence relations (set aside by you in SET-001) |
| thm | Equivalence Relations and Partitions | missing | Needs: equivalence relations (set aside by you in SET-001) |
| thm | Universal Property of the Quotient Map | missing | Needs: equivalence relations (set aside by you in SET-001) |
