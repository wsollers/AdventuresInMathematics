import Aim.SetTheory.Theorems.Product
import Aim.Relations.Interface.Relation

/-!
# Domain, range and converse of a relation

Statements are exercises for the learner, ordered by dependency.

Throughout, `X` and `Y` are types, `R` is a relation between elements of `X`
and elements of `Y`, `A` is a set of elements of `X`, `B` is a set of
elements of `Y`, `x` is an element of `X` and `y` is an element of `Y`.

Sources: Feferman, *The Number Systems*, §2.3, p. 40, for the domain and the
range; Givant, *Introduction to Relation Algebras*, §1.2, p. 6, for the
converse.
-/

namespace Aim
namespace Relation

universe u v

/-- An element `x` belongs to the domain of `R` exactly when `(x, y) ∈ R`
for some `y`. Feferman (2:3-15). -/
theorem mem_domain_iff {X : Type u} {Y : Type v} {R : Relation X Y} {x : X} :
    x ∈ R.domain ↔ ∃ y : Y, (x, y) ∈ R := by
  constructor
  . --
    intro hxDomain
    rw [domain] at hxDomain
    exact hxDomain
  . --
    intro hxyInR
    rw [domain]
    exact hxyInR


/-- An element `y` belongs to the range of `R` exactly when `(x, y) ∈ R`
for some `x`. Feferman (2:3-16). -/
theorem mem_range_iff {X : Type u} {Y : Type v} {R : Relation X Y} {y : Y} :
    y ∈ R.range ↔ ∃ x : X, (x, y) ∈ R := by
  constructor
  . --
    rw [range]
    intro hyR
    exact hyR
  . --
    rw [range]
    intro hxR
    exact hxR

/-- A relation is contained in the product of its domain and its range.
Feferman (2:3-17). -/
theorem subset_domain_prod_range {X : Type u} {Y : Type v} (R : Relation X Y) :
    R ⊆ R.domain ×ˢ R.range := by
  rw [domain, range]
  intro hXxY hxy
  rw [Set.prod]
  have hX := hXxY.fst
  have hY := hXxY.snd
  constructor
  . --
    exact ⟨hXxY.snd, hxy⟩
  . --
    exact ⟨hXxY.fst, hxy⟩

/-- `R` is a relation between elements of `A` and elements of `B` exactly
when its domain lies in `A` and its range lies in `B`. The domain and the
range are therefore the smallest sets that `R` holds between.

The forward direction is Feferman (2:3-18). The converse follows from
(2:3-17) and (2:3-14). -/
theorem subset_prod_iff {X : Type u} {Y : Type v} {R : Relation X Y}
    {A : Set X} {B : Set Y} :
    R ⊆ A ×ˢ B ↔ R.domain ⊆ A ∧ R.range ⊆ B := by
  rw [Set.subset_def]
  constructor
  . --
    intro hR
    constructor
    . --
      rw [Set.subset_def]
      intro x
      intro hxD
      rw [mem_domain_iff] at hxD
      obtain ⟨y, hxy⟩ := hxD
      have kk := hR _ hxy
      rw [Set.mem_prod_iff] at kk
      exact kk.1
    . --
      rw [Set.subset_def]
      intro x
      intro hxD
      rw [mem_range_iff] at hxD
      obtain ⟨y, hxy⟩ := hxD
      have kk := hR _ hxy
      rw [Set.mem_prod_iff] at kk
      exact kk.2
  . --
    intro llhs
    have rInProd := subset_domain_prod_range R
    have hProd : R.domain ×ˢ R.range ⊆ A ×ˢ B := by
      have gg := Set.prod_mono llhs.1 llhs.2
      exact gg
    exact Set.subset_trans rInProd hProd

-- ## The converse

/-- The pair `(y, x)` belongs to the converse of `R` exactly when `(x, y)`
belongs to `R`.

For a pair `p` that is not written out, use `y := p.1` and `x := p.2`. -/
theorem mem_converse_iff {X : Type u} {Y : Type v} {R : Relation X Y} {x : X} {y : Y} :
    (y, x) ∈ R.converse ↔ (x, y) ∈ R := by
  constructor
  . --
    intro hconv
    unfold converse at hconv
    rw [Set.mem_setOf_iff] at hconv
    exact hconv
  . --
    intro hReg
    unfold converse
    exact hReg

/-- The converse of the converse of `R` is `R`. -/
theorem converse_converse {X : Type u} {Y : Type v} (R : Relation X Y) :
    R.converse.converse = R := by
  apply Set.ext
  intro ⟨x, y⟩
  rw [mem_converse_iff]
  rw [mem_converse_iff]


end Relation
end Aim
