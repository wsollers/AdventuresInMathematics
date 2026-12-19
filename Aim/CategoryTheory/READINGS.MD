# Adventures in Mathematics — Category Theory Reading Guide

The source for `Aim/CategoryTheory/`.

Page and section numbers are the printed ones. An entry marked **verify**
was taken from the table of contents and has not been read on the page; it
must be settled there before it is cited in notes.

## The book

**Saunders Mac Lane — *Categories for the Working Mathematician*, 2nd
edition.** Chosen by the user on 18 December 2026 ("Mac Lane is the book
for CategoryTheory").

The library holds it under two entries: "Categories for the working
mathematician" (Mac Lane) and "Category Theory for the Working
Mathematician" (Saunders Mac Lane). The printed pages agree; the PDF pages
differ by two (printed p. 7 is PDF page 15 in the first and 17 in the
second). The pages below were read in the first.

## How it is to be read

The user's words, 18 December 2026: "I'd like to learn a small concept per
unit time so when I hit abstract algebra i am not lost."

So the reading is one small concept at a time, ahead of abstract algebra.
The size of a concept and the unit of time are not fixed here.

## Chapter I, "Categories, Functors, and Natural Transformations"

| § | Title | From p. | Read on the page |
|---|---|---|---|
| 1 | Axioms for Categories | 7 | pp. 7–9, 18 December 2026 |
| 2 | Categories | 10 | p. 10 only, 18 December 2026 |
| 3 | Functors | 13 | no (**verify**) |
| 4 | Natural Transformations | 16 | no (**verify**) |
| 5 | Monics, Epis, and Zeros | 19 | no (**verify**); its exercises on p. 21 were seen |
| 6 | Foundations | 21 | pp. 21–22, 18 December 2026; p. 23 not read |
| 7 | Large Categories | 24 | no (**verify**) |
| 8 | Hom-Sets | 27 | p. 27 only, 18 December 2026 |

What the pages read say:

- **§1, pp. 7–9.** A metagraph: objects, arrows, and two operations,
  Domain and Codomain. A metacategory: a metagraph with Identity and
  Composition, the composite `g ∘ f` being given when `dom g = cod f`,
  subject to associativity (1) and the unit law (2). The axioms are stated
  with no set theory, and a metacategory is any interpretation that
  satisfies them. Examples: all sets with all functions; all groups with
  their homomorphisms; all topological spaces with continuous functions.
  `g ∘ f` applies `f` first. The arrows-only form, with three axioms, is
  equivalent to the first; the proof is left as an exercise (p. 9).
- **§2, p. 10.** A category, as distinguished from a metacategory, is an
  interpretation of the same axioms within set theory: a set `O` of
  objects, a set `A` of arrows, functions `dom` and `cod`, and `id` and
  composition on the set of composable pairs. `hom(b, c)` is the set of
  arrows from `b` to `c`. First examples: the categories 0, 1 and 2.
- **§6, pp. 21–22.** "The set of all groups" needs a comprehension
  principle that cannot be allowed in general. Mac Lane assumes one
  universe `U`, calls its elements small sets, and defines `Set` and `Grp`
  as the categories of small sets and of small groups.
- **§8, p. 27.** A category defined by hom-sets: a set of objects, a set
  `hom(a, b)` for each pair, composition and identities, the same two
  axioms, and a disjointness axiom (v). It is stated to be equivalent to
  the definition of §2.

## The later chapters

From the table of contents; none was read (**verify** each before citing).

| Chapter | Title | From p. |
|---|---|---|
| II | Constructions on Categories | 31 |
| III | Universals and Limits | 55 |
| IV | Adjoints | 79 |
| V | Limits | 109 |
| VI | Monads and Algebras | 137 |
| VII | Monoids | 161 |
| VIII | Abelian Categories | 191 |
| IX | Special Limits | 211 |
| X | Kan Extensions | 233 |
| XI | Symmetry and Braiding in Monoidal Categories | 251 |
| XII | Structures in Categories | 267 |

## Where the book and Lean differ

| Point | Mac Lane | Lean |
|---|---|---|
| The axioms and what satisfies them | a metacategory is any interpretation; a category is one within set theory | one `structure` or `class`: its data fields are the operations, its proof fields are the axioms, and an instance satisfies them |
| Size | one universe `U`; small sets | universe levels |
| Composition | defined when `dom g = cod f` | either a function that takes a proof of `dom g = cod f`, or a type of arrows for each pair of objects (the form of §8) |
| Disjoint hom-sets | axiom (v) of §8 | not needed when each pair of objects has its own type of arrows |

Not decided: which of the two forms of composition is written first. The
user's question on this, and the comparison with a signature and a
structure of model theory, are in the working notes, Q536.

## Lean

`Aim/CategoryTheory/CategoryTheory.lean` is a placeholder with no
declarations. Nothing from the book is written yet.
