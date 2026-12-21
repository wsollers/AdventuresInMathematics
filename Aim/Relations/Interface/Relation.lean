import Aim.SetTheory.Product

/-!
# Relations

A relation between elements of `X` and elements of `Y` is a set of ordered
pairs `(x, y)` with `x : X` and `y : Y`. It is an abbreviation, not a new
type: a relation is a set, so membership, inclusion, union, intersection,
difference and complement of relations are the set operations, and every set
theorem applies to a relation as stated.

`(x, y) ∈ R` says that `R` holds between `x` and `y`.

"`R` is a relation between elements of `A` and elements of `B`", for sets
`A` and `B`, is the statement `R ⊆ A ×ˢ B`. The domain and the range of `R`
are the smallest such sets.

The image `R.image A` is the set of all `y` that `R` relates to some
element of `A`, and the preimage `R.preimage B` is the set of all `x` that
`R` relates to some element of `B`. The range is the image of everything
and the domain is the preimage of everything.

Lean has no type of relations. It writes a relation as a two-place predicate
`X → Y → Prop`. This file does not use that form; the link between the two is
part of the design in `architecture/relations-functions-maps.md`.

Sources: Feferman, *The Number Systems*, §2.3, pp. 39–40; Enderton,
*Elements of Set Theory*, chapter 3, p. 40, and p. 44 for the converse,
which he calls the inverse; Jech, *Set Theory*, 3rd edition, chapter 1,
p. 10; Givant, *Introduction to Relation Algebras*, §1.2, p. 6, for the
converse; Suppes, *Axiomatic Set Theory*, Definition 9, p. 65, and
Enderton, p. 44, for the image. The reading guide is
`Aim/Relations/READINGS.MD`.
-/

namespace Aim

universe u v

/-- A relation between elements of `X` and elements of `Y` is a set of
ordered pairs. -/
abbrev Relation (X : Type u) (Y : Type v) [SetModel (X × Y)] : Type (max u v) :=
  Set (X × Y)

namespace Relation

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- The domain of `R`: the set of all `x` such that `(x, y) ∈ R` for some
`y`. Feferman (2:3-15). -/
def domain [SetModel X] (R : Relation X Y) : Set X :=
  {x | ∃ y : Y, (x, y) ∈ R}

/-- The range of `R`: the set of all `y` such that `(x, y) ∈ R` for some
`x`. Feferman (2:3-16). -/
def range [SetModel Y] (R : Relation X Y) : Set Y :=
  {y | ∃ x : X, (x, y) ∈ R}

/-- The converse of `R`: the pairs of `R` with their entries exchanged. The
pair `(y, x)` belongs to the converse exactly when `(x, y) ∈ R`.

The converse of a relation between elements of `X` and elements of `Y` is a
relation between elements of `Y` and elements of `X`. Textbooks write it
`R⁻¹`; here `⁻¹` is kept for the inverse in a field. -/
def converse [SetModel (Y × X)] (R : Relation X Y) : Relation Y X :=
  {p | (p.2, p.1) ∈ R}

/-- The image of `A` under `R`: the set of all `y` such that `(x, y) ∈ R`
for some `x ∈ A`. Suppes writes it `R″A` (Definition 9, p. 65).

The image takes a set. The set of all second terms of `R` is `R.range`. -/
def image [SetModel X] [SetModel Y] (R : Relation X Y) (A : Set X) : Set Y :=
  {y | ∃ x : X, x ∈ A ∧ (x, y) ∈ R}

/-- The preimage of `B` under `R`: the set of all `x` such that `(x, y) ∈ R`
for some `y ∈ B`. It is the image of `B` under the converse of `R`.

For a relation that is not the graph of a function, "some `y`" matters:
the preimage of a union is the union of the preimages, but the preimage of
an intersection is only contained in the intersection of the preimages,
and the preimage of a complement need not be the complement of the
preimage. -/
def preimage [SetModel X] [SetModel Y] (R : Relation X Y) (B : Set Y) : Set X :=
  {x | ∃ y : Y, y ∈ B ∧ (x, y) ∈ R}

end Relation

end Aim
