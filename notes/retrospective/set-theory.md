# Retrospective: set theory

Written 27 December 2026 for CHAL-001 in [TODO.md](../../TODO.md). It covers
`Aim/SetTheory/`. Entries 1 to 10 of the main theorems were proposed by Claude;
William added the subjects of 11 to 13 the same day, and Claude chose the
theorems for them.

## Where the subject stands

| | Count |
|---|---:|
| Theorems | 401 |
| Proved | 368 |
| Open | 33 |

The set theory modules build. Lean's own check finds no proved theorem that
rests on an open one. Two instances do: the certificates of the two ordered
pairs, each resting on its own pair law.

The open proofs are in five files:

| File | Open |
|---|---:|
| [Finite.lean](../../Aim/SetTheory/Theorems/Finite.lean) | 18 |
| [Cover.lean](../../Aim/SetTheory/Theorems/Cover.lean) | 10 |
| [Predicates.lean](../../Aim/SetTheory/Theorems/Predicates.lean) | 2 |
| [KuratowskiPair.lean](../../Aim/SetTheory/Constructions/KuratowskiPair/KuratowskiPair.lean) | 2 |
| [LeanPair.lean](../../Aim/SetTheory/Constructions/LeanPair/LeanPair.lean) | 1 |

## The main theorems

His rule: "think like a book the main ones are the ones that are important to
dissect. not every little one." So there are thirteen entries. Where a theorem has
several forms, the most general one is listed and stands for the rest.

| # | Theorem | In English | Proof |
|---:|---|---|---|
| 1 | `eq_iff_subset_and_subset` | Two sets are equal exactly when each is a subset of the other. | done |
| 2 | `sUnion_subset_iff`, `subset_sInter_iff` | The union is the smallest set containing every member; the intersection is the largest set inside every member. | done |
| 3 | `inter_iUnion`, `union_iInter` | Each of ∩ and ∪ distributes over any number of the other. | done |
| 4 | `compl_iUnion`, `compl_iInter` | De Morgan: the complement exchanges union and intersection. | done |
| 5 | `sdiff_iUnion` | De Morgan inside a set `S`, where there must be at least one index. | done |
| 6 | `iUnion_iInter_subset` | A union of intersections lies in the intersection of the unions. | done |
| 7 | `powerset_iInter`, `iUnion_powerset_subset` | The power set keeps intersections, and gives only an inclusion for unions. | done |
| 8 | `pair_eq_pair_iff` | When two unordered pairs are equal. | done |
| 9 | `kuratowskiPair_eq_iff` | The set `{ {a}, {a, b} }` remembers the order of `a` and `b`. | open |
| 10 | `Finite.induction_on` | Induction on finite sets, adding one new element at a time. | open |
| 11 | `mem_powerset_iff`, `subset_sUnion`, `subset_powerset_iff_sUnion_subset` | How ∈ and ⊆ turn into each other (see below). | done |
| 12 | `sUnion_mono`, `sInter_anti` | More sets in the collection: a larger union, a smaller intersection. | done |
| 13 | `Covers.mono`, `Covers.subset`, `Covers.trans` | A larger collection still covers; a smaller set is still covered; covers can be chained. | open |

### Entry 11: member, subset and inclusion

"Subset" and "inclusion" are two words for the one relation ⊆. The interplay is
between ⊆ and ∈, and it is easy to lose because a set can be a member of a
collection and a subset of a set at the same time.

| From | To | Theorem |
|---|---|---|
| `S ⊆ T` | `S ∈ 𝒫 T` | `mem_powerset_iff`, both ways |
| `S ∈ C` | `S ⊆ ⋃₀ C` | `subset_sUnion`, one way |
| `S ∈ C` | `⋂₀ C ⊆ S` | `sInter_subset`, one way |
| `C ⊆ 𝒫 S` | `⋃₀ C ⊆ S` | `subset_powerset_iff_sUnion_subset`, both ways |
| `x ∈ S` and `S ⊆ T` | `x ∈ T` | `mem_of_mem_of_subset` |

### How 11, 12 and 13 fit together

`C.Covers S` is defined as `S ⊆ ⋃₀ C`. So a cover is an inclusion into a
union, and monotonicity can act on either side of it: on the collection or on
the set.

## What to dissect, and what is already written

| # | The question worth asking | Already written | Missing |
|---:|---|---|---|
| 1 | Which axiom is this, and what would a "set" be without it? | Q75 and Q76, on the proof steps | the analysis |
| 2 | How is this the supremum and infimum of order theory? What happens for an empty collection? | Q520, the argument for the union; Q202, union as least upper bound | the empty collection; the link to ℝ |
| 3 | Does either law need the index set to be finite or nonempty? | nothing | all of it |
| 4 | Which direction uses excluded middle? | Q202, in full | a concrete case |
| 5 | What are the two sides when there are no indices? | the comment on `sdiff_biUnion` answers it | a notes entry |
| 6 | Why is it not an equality? | the comment says the reverse fails | an example; the link to pointwise and uniform statements in analysis |
| 7 | Why does the union lose equality and the intersection not? | Q611, with the example | when equality does hold |
| 8 | What if `a = b`? | Q509, on the proof | the analysis |
| 9 | What does `{ {a}, {a, b} }` become when `a = b`, and does the law survive? | nothing | the proof, then the analysis |
| 10 | Why ask that the new element is not already in the set? | the comment on the theorem; Q364 | the proof, then the analysis |
| 11 | From `x ∈ S` and `S ∈ C`, why not `x ∈ C`? Which of the one-way rows have a converse that fails? | Q528, on the first question; Q512, on the word "subset" | examples for the second |
| 12 | Why does the union grow while the intersection shrinks? If the unions are included, are the collections? | Q530, on the proofs | the analysis |
| 13 | Which side of the cover does each law change? Why need a member of `C` not lie inside `S`? | the header of `Cover.lean`, on the second question | the proofs, then the analysis; the link to compactness on ℝ |

The questions are left as questions. Answering them is stage 2.

Entries 5 and 6 are the best for trying the rubric: 5 has a hypothesis to
drop, and 6 has a converse to break.

## Left out on purpose

- Membership lemmas, except `mem_powerset_iff`, and the laws for `∅` and
  `univ`.
- The finite forms of 3 and 4, and the forms over a set of indices or over a
  collection.
- `Class.lean`, `Collection.lean` and `Family.lean`, which mostly repeat the
  set laws for other kinds of object: 156 of the 401 theorems.
- The symmetric difference. Its laws matter as an example of a ring, so
  `symmDiff_assoc` could be taken up again with algebra.
- The other seven cover statements, which are quick uses of the three in 13.

## Two theorems a book has and the project does not

- **There is no set of all sets.** Enderton, *Elements of Set Theory*, Theorem
  2A, p. 22. It would be stated for `ZFCSet`. No backlog entry was found.
- **Cantor's theorem:** no function from a set onto its power set. It is
  already planned under CARD-001.

## Upkeep found on the way

The [reading guide](../../Aim/SetTheory/READINGS.MD) says that
`Aim/Relations/Functions` does not exist yet. It does.

## How this was checked

- Counts: `python scripts/proof_status.py --folder SetTheory --files`.
- Open proofs underneath: `python scripts/sorry_audit.py --module
  Aim.SetTheory.SetTheoryAggregator`.
- Notes: a search of the working notes for each theorem's name. A note that
  discusses a theorem without naming it would have been missed.
