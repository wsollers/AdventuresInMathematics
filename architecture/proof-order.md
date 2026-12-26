# The order to do the open proofs in

Recorded 16 December 2026, and made again on 17 December 2026. On the
second day the compiled project had 569 declarations with a `sorry` of
their own, in 55 files: 560 theorems, 8 definitions and 1 instance.

Every open declaration is listed by name, in the order to do it, in
[proof-order-listing.md](proof-order-listing.md). This file gives the
order of the files and the reasons for it.

On 16 December there were 554 open declarations. The count of files
recorded that day, 53, was wrong: the tables listed 52. The three files
added since are `Successor`, `GeneratedFrom` and `IsPeanoSystem`.

**From relations to the monoids on N, use [proof-path-relations-to-monoid.md](proof-path-relations-to-monoid.md).** It was made on 26
December 2026, after the files for relations, functions and algebra were
rewritten. The entries below for those files are out of date.

Working through the files in the order below, every lemma a proof can cite
is already proved when the proof is written. Within a file, go from the top
to the bottom, except for the four reorders listed under
[Where the file order is wrong](#where-the-file-order-is-wrong).

This is a snapshot. The counts go out of date as proofs are written and
statements are added; [How this was made](#how-this-was-made) says how to
make it again.

## What is exact and what is a reading

- **The order of the files is exact.** A proof can cite only what its file
  imports and what stands above it in the same file. The order is read from
  the `import` lines, after `lake build` passed (282 jobs).
- **The reorders and the gaps are a reading by Claude.** A proof that is
  `sorry` cites nothing, so Lean cannot say what it will need. The statements
  were read in `Operation`, `Field`, `Halves`, `AbsoluteValue`, `Finite`,
  `Chains`, `Progressions`, `MetricSubsets` and the natural-number files.
  The other files were checked by the names of their lemmas only, and may
  hold more lemmas that stand above what they need.

## The order

The tracks do not depend on each other until the last one. Inside a track,
go in the order shown. "Needs first" names the files with open proofs that
the file imports, directly or through other files.

### Start here

Peano systems, and four single proofs that other declarations rest on.

| File | Open | Note |
|---|---:|---|
| [PeanoSystem/Theorems/Successor](../Aim/PeanoSystem/Theorems/Successor.lean) | 6 | needs nothing; top to bottom |
| [PeanoSystem/Theorems/Recursion](../Aim/PeanoSystem/Theorems/Recursion.lean) | 1 | `recursion`; 9 proved theorems rest on it |
| [SetTheory/Constructions/LeanPair/LeanPair](../Aim/SetTheory/Constructions/LeanPair/LeanPair.lean) | 1 | `orderedPair_eq_iff` |
| [Relations/Functions/Theorems/Graph](../Aim/Relations/Functions/Theorems/Graph.lean) | 1 | `Relation.total_and_singleValued_iff` |
| [IdentityAndEquality/.../Satisfies/Identity](../Aim/IdentityAndEquality/Constructions/LeanEquality/Satisfies/Identity.lean) | 1 | `instIdentityEq` |
| [Induction/GeneratedFrom](../Aim/Induction/GeneratedFrom.lean) | 5 | needs nothing; top to bottom |
| [PeanoSystem/Theorems/IsPeanoSystem](../Aim/PeanoSystem/Theorems/IsPeanoSystem.lean) | 4 | after `Graph` and `GeneratedFrom`; 3 proved declarations rest on `PeanoSystem.isPeanoSystem` |

### Algebra

A straight chain.

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [Algebra/Theorems/Operation](../Aim/Algebra/Theorems/Operation.lean) | 32 | nothing |
| 2 | [Algebra/Theorems/Field](../Aim/Algebra/Theorems/Field.lean) | 56 | 1 |
| 3 | [Algebra/CoordinateSpace/VectorOperations](../Aim/Algebra/CoordinateSpace/VectorOperations.lean) | 8 | 2; 8 proved declarations rest on these |
| 4 | [OrderedField/Division/Inverse](../Aim/Algebra/Theorems/OrderedField/Division/Inverse.lean) | 26 | 2 |
| 5 | [OrderedField/Division/Division](../Aim/Algebra/Theorems/OrderedField/Division/Division.lean) | 38 | 4 |
| 6 | [OrderedField/Division/Halves](../Aim/Algebra/Theorems/OrderedField/Division/Halves.lean) | 15 | 5 |
| 7 | [OrderedField/AbsoluteValue/AbsoluteValue](../Aim/Algebra/Theorems/OrderedField/AbsoluteValue/AbsoluteValue.lean) | 40 | 6; do it after Order theory 3, see the gaps |
| 8 | [Analysis/RealLine/Bounds/Bounds](../Aim/Analysis/RealLine/Bounds/Bounds.lean) | 2 | 7 |
| 9 | [Analysis/RealLine/Bounds/BoundsAlgebra](../Aim/Analysis/RealLine/Bounds/BoundsAlgebra.lean) | 4 | 8 |

### Sets

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [SetTheory/Theorems/Pair](../Aim/SetTheory/Theorems/Pair.lean) | 3 | nothing |
| 2 | [SetTheory/Constructions/KuratowskiPair](../Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean) | 2 | 1 |
| 3 | [SetTheory/Theorems/Predicates](../Aim/SetTheory/Theorems/Predicates.lean) | 2 | nothing |
| 4 | [SetTheory/Theorems/Complement](../Aim/SetTheory/Theorems/Complement.lean) | 4 | nothing |
| 5 | [SetTheory/Theorems/Indexed](../Aim/SetTheory/Theorems/Indexed.lean) | 28 | 4 |
| 6 | [SetTheory/Theorems/SymmetricDifference](../Aim/SetTheory/Theorems/SymmetricDifference.lean) | 17 | 4 |
| 7 | [SetTheory/Theorems/Finite](../Aim/SetTheory/Theorems/Finite.lean) | 18 | 4; do it after 5, see the gaps |
| 8 | [SetTheory/Theorems/IndexSets](../Aim/SetTheory/Theorems/IndexSets.lean) | 28 | 5 |
| 9 | [SetTheory/Theorems/Powerset](../Aim/SetTheory/Theorems/Powerset.lean) | 10 | 5 |
| 10 | [SetTheory/Theorems/Cover](../Aim/SetTheory/Theorems/Cover.lean) | 10 | 5 |
| 11 | [Relations/Functions/Theorems/Image](../Aim/Relations/Functions/Theorems/Image.lean) | 4 | `Graph` |

Decided 21 December 2026: `IndexSets` (8) is done straight after `Indexed`
(5), ahead of `SymmetricDifference` (6) and `Finite` (7). This is the order
of `Aim/SetTheory/READINGS.MD`. `Indexed` was finished the same day. The
numbers in the table are kept. Notes Q579 and Q597.

### Order theory

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [OrderTheory/Monotone](../Aim/OrderTheory/Monotone.lean) | 2 | nothing |
| 2 | [OrderTheory/SetOrder](../Aim/OrderTheory/SetOrder.lean) | 7 | nothing |
| 3 | [OrderTheory/MinMaxComparisons](../Aim/OrderTheory/MinMaxComparisons.lean) | 12 | nothing |
| 4 | [OrderTheory/Chains](../Aim/OrderTheory/Chains.lean) | 27 | nothing |
| 5 | [OrderTheory/Inclusion](../Aim/OrderTheory/Inclusion.lean) | 12 | Sets 5 |
| 6 | [OrderTheory/ClosureSystem](../Aim/OrderTheory/ClosureSystem.lean) | 29 | 5 |
| 7 | [OrderTheory/Intervals](../Aim/OrderTheory/Intervals.lean) | 2 | 2 and 5 |

### Natural numbers

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [Algebra/Theorems/Divisibility](../Aim/Algebra/Theorems/Divisibility.lean) | 14 | nothing |
| 2 | [NaturalNumbers/Theorems/WellOrdering](../Aim/NumberSystems/NaturalNumbers/Theorems/WellOrdering.lean) | 1 | nothing |
| 3 | [NaturalNumbers/Theorems/Exponentiation](../Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean) | 7 | nothing |
| 4 | [NaturalNumbers/Theorems/Divisibility](../Aim/NumberSystems/NaturalNumbers/Theorems/Divisibility.lean) | 14 | 1, 2, `Recursion` |
| 5 | [NaturalNumbers/Theorems/Division](../Aim/NumberSystems/NaturalNumbers/Theorems/Division.lean) | 6 | 4 |
| 6 | [NaturalNumbers/Theorems/LowestTerms](../Aim/NumberSystems/NaturalNumbers/Theorems/LowestTerms.lean) | 4 | 4 |
| 7 | [NaturalNumbers/Theorems/GCD](../Aim/NumberSystems/NaturalNumbers/Theorems/GCD.lean) | 7 | 6 |
| 8 | [Analysis/Sequences/Progressions](../Aim/Analysis/Sequences/Progressions.lean) | 6 | `Recursion`; do it after 3, see the gaps |
| 9 | [Analysis/Calculus/Calculus](../Aim/Analysis/Calculus/Calculus.lean) | 1 | 3, `Field`, `SquareRoot` |

### Metalanguage

Independent of everything else.

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [MetaLanguage/Algorithms/Text](../Aim/MetaLanguage/Algorithms/Text.lean) | 7 | nothing |
| 2 | [MetaLanguage/Nat](../Aim/MetaLanguage/Nat.lean) | 17 | 1 |

### Metric and topology

Last. It needs the algebra, sets and order tracks.

| # | File | Open | Needs first |
|---|---|---:|---|
| 1 | [Topology/TopologicalSpaces/TopologicalSpace](../Aim/Topology/TopologicalSpaces/TopologicalSpace.lean) | 1 | `Field`, `Intervals`, `Powerset` |
| 2 | [MetricSpaces/Metric/Metric](../Aim/MetricSpaces/Metric/Metric.lean) | 1 | `AbsoluteValue` |
| 3 | [MetricSpaces/Spaces/MetricSpaces](../Aim/MetricSpaces/Spaces/MetricSpaces.lean) | 1 | 1, 2, `MinMaxComparisons` |
| 4 | [MetricSpaces/Metric/CoordinateDistances](../Aim/MetricSpaces/Metric/CoordinateDistances.lean) | 2 | 2 |
| 5 | [MetricSpaces/Metric/FunctionSupremumDistance](../Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean) | 2 | 2, `Intervals` |
| 6 | [NormedSpaces/Norms/Norm](../Aim/NormedSpaces/Norms/Norm.lean) | 1 | 2 |
| 7 | [MetricSpaces/Spaces/MetricSubsets](../Aim/MetricSpaces/Spaces/MetricSubsets.lean) | 14 | 3 |
| 8 | [Analysis/Euclidean/Euclidean](../Aim/Analysis/Euclidean/Euclidean.lean) | 4 | 3, 4, `SquareRoot` |
| 9 | [NormedSpaces/Spaces/NormedR2](../Aim/NormedSpaces/Spaces/NormedR2.lean) | 1 | 6, 8, `VectorOperations` |

Nine of the open declarations in this track are not theorems. They are
definitions and one instance whose proof fields are open:
`TopologicalSpaces.RealLine`, `absolute_value_metric`,
`TopologicalSpace.ofDist`, `Vector.maxMetric`, `Vector.taxicabMetric`,
`function_supremum_distance_metric`, `Norm.inducedMetric`,
`Vector.euclideanMetric` and `NormedSpaces.R2`.

### Borrowed

[Borrowed/SquareRoot](../Aim/Borrowed/SquareRoot.lean) holds
`exists_nonneg_square_root`, the borrowed statement of BOR-001 in
[TODO.md](../TODO.md). It stays open until it is repaid by a proof from
completeness, so `Calculus`, `Euclidean` and `NormedR2` rest on it whatever
order is chosen.

## Where the file order is wrong

In these four files an earlier lemma most naturally cites a later one.

- **`Operation.lean`.** Do the addition and negation block (lines 651 to
  777) before the subtraction block (lines 492 to 639).
  `sub_sub_cancel_left` and `sub_add_eq_add_sub` want `add_right_comm`;
  `sub_right_inj` wants `add_right_inj` and `neg_inj`; `sub_left_inj` wants
  `add_left_inj`.
- **`Field.lean`.** Do `inv_inv`, `mul_inv`, `mul_div_mul_left` and
  `mul_div_mul_right` (lines 498 to 561) before `div_add_div` and
  `div_sub_div` (lines 464 to 471). Do `inv_one` (283) after
  `inv_eq_of_mul_eq_one_right` (318).
- **`Halves.lean`.** Do `two_mul` and `mul_two` (82 to 89) before
  `add_halves` (44).
- **`AbsoluteValue.lean`.** Do `abs_sub_abs_le_abs_sub` (414) before
  `abs_abs_sub_abs_le_abs_sub` (251).

The line numbers are those of 16 December 2026, and were the same on 17
December 2026.

## Lemmas whose file does not import what they want

For each, add the import or prove the step in place.

| Lemma | In | Wants | Which is in |
|---|---|---|---|
| `Set.Finite.sUnion` | `SetTheory/Theorems/Finite` | `Set.sUnion_empty` | `SetTheory/Theorems/Indexed` |
| `lt_abs`, `le_abs`, `abs_le_max_abs_abs` | `OrderedField/AbsoluteValue/AbsoluteValue` | `lt_max_iff`, `le_max_iff` | `OrderTheory/MinMaxComparisons` |
| `Sequence.partialSum_geometric_of_ratio_one` | `Analysis/Sequences/Progressions` | `NaturalNumbers.one_pow` | `NaturalNumbers/Theorems/Exponentiation` |

Whether adding each import is free of an import cycle was not checked.

## How this was made

1. `lake build`, which passed.
2. `lake env lean scripts/ProofMap.lean` with `AIM_PROOF_MAP_OUT` set, for
   the declarations with a `sorry` of their own, their files, lines and
   statements. `python scripts/proof_map.py` runs the same script and
   writes `site/proof-map/data.json`.
3. `python scripts/sorry_audit.py`, for the proved declarations that rest on
   an open one (32 on 16 December 2026, 35 on 17 December 2026).
4. The `import` lines of the files under `Aim/`, followed through every
   chain. A file with open proofs comes after each file with open proofs
   that it imports.
5. The statements of the open proofs, read for an earlier lemma that wants a
   later one or one from a file that is not imported.

Steps 1 to 4 can be repeated by a tool. Step 5 is a reading and has no
script.

The listing in [proof-order-listing.md](proof-order-listing.md) puts the
tracks in one line: start here, sets, order theory, algebra, natural
numbers, metalanguage, metric and topology, borrowed. Sets and order theory
stand before algebra in it so that `MinMaxComparisons` is done before
`AbsoluteValue`.
