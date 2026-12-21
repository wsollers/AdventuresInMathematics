import Aim.SetTheory.Theorems.Membership
import Aim.Relations.Interface.FunctionGraph
import Aim.Relations.Theorems.Relation

/-!
# Relations that are total on a set

Statements are exercises for the learner, ordered by dependency.

`R.TotalOn A` says that every element of `A` has at least one output. The
two statements here say the same thing in other words:

* `totalOn_iff_subset_domain`: `R` is total on `A` exactly when `A` is
  contained in the domain of `R`.
* `totalOn_univ_iff`: total on the set of all elements of `X` is `R.Total`.

Throughout, `X` and `Y` are types, `R` is a relation between elements of `X`
and elements of `Y`, `A` is a set of elements of `X`, `x` is an element of
`X` and `y` is an element of `Y`.

The design is `architecture/relations-functions-maps.md`, "Properties".
-/

namespace Aim
namespace Relation

universe u v

variable {X : Type u} {Y : Type v} [SetModel (X × Y)]

/-- `R` is total on `A` exactly when every element of `A` is in the domain
of `R`. -/
theorem totalOn_iff_subset_domain [SetModel X]
    {R : Relation X Y} {A : Set X} :
    R.TotalOn A ↔ A ⊆ R.domain := by
  rw [TotalOn]
  constructor
  . -- (⇒) every element of A has a value, so A is inside the domain
    intro htot
    rw [Set.subset_def]
    intro x hxA
    have hex := htot x hxA
    rw [mem_domain_iff]
    exact hex
  . -- (⇐) an element of the domain has a value
    rw [Set.subset_def]
    intro hsub
    intro a haA
    have hex := ((hsub a) haA)
    rw [mem_domain_iff] at hex
    exact hex

/-- `R` is total on the set of all elements of `X` exactly when `R` is
total. -/
theorem totalOn_univ_iff [SetModel X] {R : Relation X Y} :
    R.TotalOn Set.univ ↔ R.Total := by
  constructor
  · intro htot x
    exact htot x Set.mem_univ
  · intro htot x _
    exact htot x

end Relation
end Aim
