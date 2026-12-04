import Aim.Relations.Interface.Relation

/-!
# Single-valued and total relations

A function from `X` to `Y` gives each element of `X` exactly one element of
`Y`. "Exactly one" is two conditions, and for a relation each can hold
without the other:

* `R` is *single-valued* when no `x` has two outputs: `(x, y₁) ∈ R` and
  `(x, y₂) ∈ R` together give `y₁ = y₂`. This is "at most one".
* `R` is *total* when every `x` has an output: `(x, y) ∈ R` for some `y`.
  This is "at least one".

A relation with both properties is the set of pairs `(x, f x)` of exactly
one function `f`. That theorem is in `Aim/Functions/Theorems/Graph.lean`,
because it needs the graph of a function.

"Well defined" means these two properties. To define a function by saying
which pairs belong to it, one shows that the set of pairs is total and
single-valued.

`Total` is about every element of the type `X`. `R.TotalOn A` asks for an
output only at the elements of a set `A`. It is the form needed when the
inputs are a set and not a whole type, as for a function defined on the
carrier set of a Peano system. `R.Total` is `R.TotalOn Set.univ`.

The two mirror properties (no `y` is the output of two inputs; every `y` is
an output) are in the design and are not written yet.

Throughout, `X` and `Y` are types, `R` is a relation between elements of `X`
and elements of `Y`, `A` is a set of elements of `X`, `x` is an element of
`X`, and `y`, `y₁` and `y₂` are elements of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, (2:3-32) and (2:3-33),
p. 47; Enderton, *Elements of Set Theory*, chapter 3, p. 42; Jech, *Set
Theory*, 3rd edition, chapter 1, p. 11. The design is
`architecture/relations-functions-maps.md`.
-/

namespace Aim

universe u v

namespace Relation

/-- `R` is single-valued: no `x` has two outputs. -/
def SingleValued {X : Type u} {Y : Type v} (R : Relation X Y) : Prop :=
  ∀ x : X, ∀ y₁ y₂ : Y, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂

/-- `R` is total: every `x` has at least one output. -/
def Total {X : Type u} {Y : Type v} (R : Relation X Y) : Prop :=
  ∀ x : X, ∃ y : Y, (x, y) ∈ R

/-- `R` is total on `A`: every `x ∈ A` has at least one output. Nothing is
said about the elements outside `A`. -/
def TotalOn {X : Type u} {Y : Type v} (R : Relation X Y) (A : Set X) : Prop :=
  ∀ x : X, x ∈ A → ∃ y : Y, (x, y) ∈ R

end Relation

end Aim
