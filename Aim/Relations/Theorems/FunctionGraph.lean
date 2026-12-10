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

/-- `R` is total on `A` exactly when every element of `A` is in the domain
of `R`. -/
theorem totalOn_iff_subset_domain {X : Type u} {Y : Type v}
    {R : Relation X Y} {A : Set X} :
    R.TotalOn A ↔ A ⊆ R.domain := by
  rw [TotalOn, domain]
  constructor
  . -- mp total on -> A subset domain
    intro hXMemA
    rw [Set.subset_def]
    intro x hXA
    have qq := hXMemA x hXA
    rw [Set.mem_setOf_iff]
    exact qq
  . -- mpr
    rw [Set.subset_def]
    intro hXAY
    intro a hXA
    have qq := ((hXAY a) hXA)
    rw [Set.mem_setOf_iff] at qq
    exact qq

/-- `R` is total on the set of all elements of `X` exactly when `R` is
total. -/
theorem totalOn_univ_iff {X : Type u} {Y : Type v} {R : Relation X Y} :
    R.TotalOn Set.univ ↔ R.Total := by
  constructor
  . --
    rw [Set.univ]
    rw [TotalOn]
    intro hx x
    have qq := hx x
    rw [Set.mem_setOf_iff] at qq
    exact (qq True.intro)
  . --
    intro htot
    rw [TotalOn]
    intro x huniv
    rw [Set.univ] at huniv
    rw [Set.mem_setOf_iff] at huniv
    exact mem_domain_iff.mp (htot x)

end Relation
end Aim
