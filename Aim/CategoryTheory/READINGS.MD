# Adventures in Mathematics — Category Theory Reading Guide

The source for `Aim/CategoryTheory/`.

Page and section numbers are the printed ones. An entry marked **verify**
was taken from the table of contents and has not been read on the page; it
must be settled there before it is cited in notes.

## Where the reading stands

**Paused by the user on 19 December 2026.** His words: "I want to pause
this while I finish proving out things (and reading the mac lane stuff) I
don't want to rush." The backlog item is CAT-001 in the root `TODO.md`.
To take the work up again, paste [CONTINUE.md](CONTINUE.md) into a new
session.

| Part of the book | Read with him | Notes document | Lean |
|---|---|---|---|
| §1, p. 7: metagraph | 18 December 2026 | part one, Definition 1.1 | `MetaCategory.lean`: `Object`, `Arrow`, `Metagraph` |
| §1, p. 7: metacategory, Identity, Composition | 19 December 2026 | part two, Definition 2.1 | `Identity`, `Identities`, `Composition` |
| §1, pp. 7–8: associativity (1), unit law (2) | 19 December 2026 | part three, Axioms 3.1 and 3.2 | `composition_assoc`, `composition_identity`, `identity_composition`, proved by him |
| §1, p. 7: the three conditions that the book does not label as axioms | 19 December 2026, at his request; read on the page by Claude | part three, Axioms 3.4 to 3.6 and the table of all five | `identity_source`, `identity_target`, `Composable`, `composition_source`, `composition_target`; the four theorems are stated and open |
| §1, p. 8: commutative diagram | 19 December 2026 | part three, Definition 3.3 and his note on one object at two vertices | none |
| §1, pp. 8–9: the metacategories of sets and of groups; the arrows-only form | not yet | none | none |
| §2, p. 10, to display (3): directed graph, composable pairs, category and its axioms | entered 19 December 2026 at his request; not yet read together | part four, Definitions 4.1 to 4.3, Axioms 4.4 to 4.7 | `CategoryTheory.lean`, empty |
| §2, p. 10 after display (3): hom-sets, the examples | not yet | none | none |

On the ladder below this is rung 1 and the first item of rung 2. He
called §1 "just MacLanes way of introducing the mechanics of category
theory" and closed it: "That effectively ends the meta-category and we
transition to regular category theory."

**Next, in his words:** "I do think we can maybe define Category, but
that is tomorrow." It goes in a namespace apart from `Aim.MetaCategory`,
which he called `Category`.

**Open, his to decide:**

1. The form of the definition: arrows with `dom` and `cod` (§2, p. 10) or
   one type of arrows for each pair of objects (§8, p. 27). Claude's
   advice was the second. Working notes Q536, Q550, Q551. With it goes
   how “a set O of objects, a set A of arrows” is written in Lean: as
   types, as the project's `Set` with the planned maps, or as his
   `ZFCSet`. Q555. **Decided 19 December 2026, "Wait for maps":** the
   project's sets and maps; no Lean for §2 until the map interface is
   written. Q557.
2. Whether the map stage of `architecture/relations-functions-maps.md`
   (level 3, stages 5 and 6; not written) is started so that sets and
   maps can be an example. His words: "we will most likely use the in
   house function for the category theory stuff and leverage the map
   interface we were planning to build." The definition of a category
   does not need it; the example does. Q551.
3. The size of a concept and the unit of time, and whether the ladder
   below is the plan.

## The book

**Saunders Mac Lane — *Categories for the Working Mathematician*, 2nd
edition.** Chosen by the user on 18 December 2026 ("Mac Lane is the book
for CategoryTheory").

The library holds it under two entries: "Categories for the working
mathematician" (Mac Lane) and "Category Theory for the Working
Mathematician" (Saunders Mac Lane). The printed pages agree; the PDF pages
differ by two (printed p. 7 is PDF page 15 in the first and 17 in the
second). The pages below were read in the first.

In the bibliography, [`all-repos.bib`](../../all-repos.bib), the key is
`MacLaneCategoriesWorkingMathematician2`. The copyright page of the second
library entry (PDF page 4) gives Graduate Texts in Mathematics 5, ISBN
978-1-4419-3123-8 for the softcover reprint, ISBN 978-1-4757-4721-8 for
the eBook, and DOI 10.1007/978-1-4757-4721-8; the bibliography entry was
corrected to these on 19 December 2026. `all-repos.bib` is merged from the
`.bib` files of the other repositories, so a new merge will bring back
the old ISBN unless it is corrected in them too.

Two other titles on categories are in the bibliography. Neither is
chosen and neither has been read for this folder:

- Ana Agore, *A First Course in Category Theory*, Springer, 2021 (key
  `AgoreFirstCourseCategoryTheory`).
- Michael A. Shulman, "Set Theory for Category Theory", arXiv:0810.1368,
  2008 (key `ShulmanSetTheoryCategoryTheory`).

## How it is to be read

The user's words, 18 December 2026: "I'd like to learn a small concept per
unit time so when I hit abstract algebra i am not lost."

So the reading is one small concept at a time, ahead of abstract algebra.
The size of a concept and the unit of time are not fixed here. A ladder
for chapter I is proposed below; he has not agreed to it.

The notes are kept in the Google Doc "Category Theory Notes", in the
Drive folder AdvancedMath beside "Set Theory Notes":
<https://docs.google.com/document/d/11HCdOpqa_L1FYRJI96hRhptu0r_lHIobgsjLYXJZCUo/edit>.
His words, 18 December 2026: "I provide the notes and you enter them into
the doc. and answer questions as if you wer a professor". Its form is
that of the "LRA Google Docs Style Guide" in the same folder.

## Chapter I, "Categories, Functors, and Natural Transformations"

All of chapter I, pp. 7–30, was read on the page on 18 December 2026
(pp. 7–10, 21–22 and 27 for Q536; the rest for Q538).

| § | Title | Pages | Exercises |
|---|---|---|---|
| 1 | Axioms for Categories | 7–9 | none printed; one proof is left as an exercise in the text, p. 9 |
| 2 | Categories | 10–12 | none printed |
| 3 | Functors | 13–15 | p. 15, five |
| 4 | Natural Transformations | 16–19 | pp. 18–19, six |
| 5 | Monics, Epis, and Zeros | 19–21 | p. 21, nine |
| 6 | Foundations | 21–24 | p. 24, two |
| 7 | Large Categories | 24–26 | none printed |
| 8 | Hom-Sets | 27–29 | none printed |
| | Notes (history) | 29–30 | |

What the pages say:

- **§1, pp. 7–9.** A metagraph: objects, arrows, and two operations,
  Domain and Codomain. A metacategory: a metagraph with Identity and
  Composition, the composite `g ∘ f` being given when `dom g = cod f`,
  subject to associativity (1) and the unit law (2). The axioms are stated
  with no set theory, and a metacategory is any interpretation that
  satisfies them. A diagram is commutative when any two paths between the
  same two vertices compose to equal arrows (p. 8). The identity arrow of
  an object is determined by the unit law (p. 8). Examples: all sets with
  all functions, a function having a specified domain and a specified
  codomain, so that the identity `S → S` and the inclusion `S → Y` differ
  unless `S = Y`; all groups with their homomorphisms; all topological
  spaces with continuous functions. `g ∘ f` applies `f` first. The
  arrows-only form, with three axioms, is equivalent to the first; the
  proof is left as an exercise (p. 9).
- **§2, pp. 10–12.** A category, as distinguished from a metacategory, is
  an interpretation of the same axioms within set theory: a set `O` of
  objects, a set `A` of arrows, functions `dom` and `cod`, and `id` and
  composition on the set `A ×_O A` of composable pairs, with the laws (3)
  for the domain and codomain of an identity and of a composite.
  `hom(b, c)` is the set of arrows from `b` to `c`. Examples, in the
  book's order: 0, 1, 2, 3 and the category of two parallel arrows; a
  discrete category (every arrow an identity) is a set; a monoid is a
  category with one object, and `hom(a, a)` is a monoid in any category; a
  group is a category with one object in which every arrow is invertible;
  `Mat_K`, with objects the positive integers and an `m × n` matrix as an
  arrow `n → m`; `Ens_V`; a preorder is a category with at most one arrow
  between two objects, and that is a reflexive and transitive relation;
  each ordinal is a preorder, so a category; `Δ` and `Finord` (pp. 11–12).
  A paragraph headed "Large Categories" on p. 12 already assumes a
  universe `U` and lists `Set`, `Set_*`, `Ens`, `Cat`, `Mon`, `Grp`, `Ab`,
  `Rng`, `CRng`, `R-Mod`, `Mod-R`, `K-Mod`, `Top`, `Toph`, `Top_*`.
- **§3, pp. 13–15.** A functor `T : C → B` is an object function and an
  arrow function with `T(1_c) = 1_{Tc}` and `T(g ∘ f) = Tg ∘ Tf` (1). First
  example: the power set functor on `Set`, sending `f` to the image map
  (p. 13). Homology and homotopy groups as functors (p. 13). From
  algebra: `GL_n : CRng → Grp`; the commutator subgroup and the
  factor-commutator functor `Grp → Ab`; the center is not a functor;
  forgetful functors (p. 14). Functors compose, and each category has an
  identity functor, so there is a metacategory of all categories and a
  category `Cat` of small ones. An isomorphism of categories is a functor
  that is a bijection on objects and on arrows (p. 14). Full (p. 14) and
  faithful (p. 15), stated also as surjective and injective on each
  `hom(c, c') → hom(Tc, Tc')`. Subcategory, inclusion functor, full
  subcategory (p. 15).
- **§4, pp. 16–19.** A natural transformation `τ : S → T` between functors
  `S, T : C → B` assigns to each object `c` an arrow `τ_c : Sc → Tc` so
  that the square for each `f : c → c'` commutes; the `τ_c` are its
  components; with every component invertible it is a natural
  isomorphism (p. 16). Examples: the determinant, `GL_n → ( )^*`
  (p. 16); the projection `G → G/[G, G]`; the map of an abelian group to
  its double character group, natural, against the isomorphism of a
  finite abelian group with its character group, which is not (p. 17);
  `Finord` and `Set_f`, leading to the definition of an equivalence of
  categories (pp. 17–18).
- **§5, pp. 19–21.** Invertible arrow, its inverse unique; isomorphic
  objects (p. 19). Monic: left cancellable. Epi: right cancellable. In
  `Set` these are the injections and the surjections. Right inverse
  (section), left inverse (retraction), split epi, split monic (p. 19).
  Idempotent, split idempotent; terminal, initial and null objects; zero
  arrow; groupoid, with the fundamental groupoid as the example (p. 20).
  Exercise 8, p. 21: in the category of triples `⟨X, e, t⟩` with `e ∈ X`
  and `t : X → X`, the natural numbers with `0` and successor are an
  initial object.
- **§6, pp. 21–24.** "The set of all groups" needs a comprehension
  principle that cannot be allowed in general (p. 21). A universe is a
  set `U` with five closure properties, (i) to (v); its elements are the
  small sets. `Set` and `Grp` are the categories of small sets and small
  groups (p. 22); neither is a small category (p. 23). The assumptions in
  axiomatic form: Zermelo-Fraenkel with choice, regularity and
  replacement, plus one universe. A class is a subset of `U`; a large
  category has classes of objects and arrows; `Cls` is not a class
  (p. 23). "Small" means a member of `U`, not of small cardinal. One
  universe gives no set for the metacategory of all sets, which is why
  §1 was given in a set-free form, as first-order axioms on undefined
  terms (p. 24).
- **§7, pp. 24–26.** Examples with their monics and epis and their
  initial and terminal objects: `Ab`; `Rng`, where `Z` is initial and
  `Z → Q` is epi but not onto; `R-Mod`; `Top` (pp. 24–25); `Toph`, where
  an arrow is not a function (p. 25); `Set_*`, `Top_*`; `Rel`, with
  relations as arrows and the relative product as composition; a
  concrete category is a category with a faithful functor to `Set`
  (p. 26).
- **§8, pp. 27–29.** A category defined by hom-sets: a set of objects, a
  set `hom(a, b)` for each pair, composition and identities, the same two
  axioms, and a disjointness axiom (v). It is stated to be equivalent to
  the definition of §2; some authors omit (v) (p. 27). A functor in the
  same terms (p. 28). An Ab-category: each hom-set an abelian group and
  composition bilinear; additive functor; enriched categories are named
  (pp. 28–29).

## A proposed ladder for chapter I

Proposed by Claude on 18 December 2026 (Q538) from the pages above. Not
agreed: he has not fixed the size of a concept or the unit of time, and
the cuts are his to change. One rung is meant for one sitting.

| Rung | § | Concept | Pages |
|---|---|---|---|
| 1 | 1 | Metagraph; metacategory; associativity and the unit law | 7–8 |
| 2 | 1 | Commutative diagram; the identity arrow is determined; the examples of sets and groups; `g ∘ f` applies `f` first | 8–9 |
| 3 | 1 | The arrows-only form and its three axioms | 9 |
| 4 | 2 | A category as an interpretation in set theory: `O`, `A`, composable pairs, `hom(b, c)`; the categories 0, 1, 2, 3 | 10–11 |
| 5 | 2 | Discrete categories; a monoid and a group as a category with one object | 11 |
| 6 | 2 | `Mat_K` and `Ens`; a preorder as a category; ordinals | 11–12 |
| 7 | 2 | The named large categories (`Set`, `Grp`, `Ab`, `Rng`, ...), names only | 12 |
| 8 | 3 | Functor: object function, arrow function, two equations; the power set functor | 13 |
| 9 | 3 | Functors in algebra: `GL_n`, the commutator subgroup, forgetful functors; the center is not one | 14 |
| 10 | 3 | Composite and identity functors; `Cat`; isomorphism of categories | 14 |
| 11 | 3 | Full, faithful; subcategory, full subcategory | 14–15 |
| 12 | 4 | Natural transformation, components, natural isomorphism; the determinant | 16 |
| 13 | 4 | `G → G/[G, G]`; the double character group; an isomorphism that is not natural | 16–17 |
| 14 | 4 | `Finord` and `Set_f`; equivalence of categories | 17–18 |
| 15 | 5 | Invertible arrow; isomorphic objects | 19 |
| 16 | 5 | Monic, epi; section, retraction; idempotent | 19–20 |
| 17 | 5 | Terminal, initial and null objects; zero arrows (exercise 8, p. 21: the natural numbers as an initial object) | 20–21 |
| 18 | 5 | Groupoid | 20 |
| 19 | 6 | Universe, small sets, `Set` and `Grp` | 21–23 |
| 20 | 6 | Classes, large categories; why §1 is set-free | 23–24 |
| 21 | 7 | `Ab`, `Rng`, `R-Mod`, `Top`: their monics, epis, initial and terminal objects | 24–25 |
| 22 | 7 | `Toph`, `Set_*`, `Rel`; concrete category | 25–26 |
| 23 | 8 | A category by hom-sets, axiom (v); a functor by hom-sets | 27–28 |
| 24 | 8 | Ab-category, additive functor | 28–29 |

Some examples use mathematics the project does not have yet: homology
and homotopy (pp. 13, 20, 25), character groups (p. 17), modules and the
tensor product (pp. 25, 28). On those rungs the definition is the
concept; the example can be read for its shape.

If the hom-set form is the one written first in Lean, rung 23 is read
straight after rung 1.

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

[`MetaCategory.lean`](MetaCategory.lean) holds the metagraph and the
metacategory of §1 (pp. 7–8), written by the user, in the namespace
`Aim.MetaCategory`: `Object`, `Arrow`, `Metagraph`, `Identity`,
`Identities`, `Composition`, and the two axioms as three theorems
(`composition_assoc`, `composition_identity`, `identity_composition`),
which he proved on 19 December 2026. The file is an exception to the
`flat-namespace` rule, recorded in `Aim/Common/conventions.json`.

In that file an arrow is a pair of a source and a target. So there is at
most one arrow between two objects, composition is defined for any two
arrows, and associativity holds with no condition (working notes Q543,
Q546). The book's metagraph allows parallel arrows (p. 7 and p. 11).

[`CategoryTheory.lean`](CategoryTheory.lean) has no declarations. It is
for §2 onward.
