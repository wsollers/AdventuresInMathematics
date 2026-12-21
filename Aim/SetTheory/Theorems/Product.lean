import Aim.SetTheory.Theorems.Subset
import Aim.SetTheory.Product

/-!
# The product of two sets

Statements are exercises for the learner, ordered by dependency.

Throughout, `X` and `Y` are types, `A` and `A'` are sets of elements of `X`,
`B` and `B'` are sets of elements of `Y`, `x` is an element of `X` and `y` is
an element of `Y`.

Source: Feferman, *The Number Systems*, §2.3, pp. 38–40.
-/

namespace Aim
namespace Set

universe u v

variable {X : Type u} [SetModel X] {Y : Type v} [SetModel Y] [SetModel (X × Y)]

/-- A pair `(x, y)` belongs to the product of `A` and `B` exactly when `x`
belongs to `A` and `y` belongs to `B`. Feferman (2:3-8).

For a pair `p` that is not written out, use `x := p.1` and `y := p.2`. -/
theorem mem_prod_iff {A : Set X} {B : Set Y}
    {x : X} {y : Y} :
    (x, y) ∈ A ×ˢ B ↔ x ∈ A ∧ y ∈ B := by
  constructor
  . -- (⇒) unfold membership in the product
    intro hxy
    constructor
    . -- x ∈ A
      rw [prod] at hxy
      rw [mem_setOf_iff] at hxy
      exact hxy.1
    . -- y ∈ B
      rw [prod] at hxy
      rw [mem_setOf_iff] at hxy
      exact hxy.2
  . -- (⇐) both memberships give membership in the product
    intro hboth
    rw [prod]
    rw [mem_setOf_iff]
    constructor
    . -- x ∈ A
      exact hboth.1
    . -- y ∈ B
      exact hboth.2

/-- The product is monotone in both sets: if `A ⊆ A'` and `B ⊆ B'` then
`A ×ˢ B ⊆ A' ×ˢ B'`. Feferman (2:3-14). -/
theorem prod_mono {A A' : Set X} {B B' : Set Y}
    (hA : A ⊆ A') (hB : B ⊆ B') :
    A ×ˢ B ⊆ A' ×ˢ B' := by
  have hAxB := prod A' B'
  rw [subset_def]
  intro hRx hRxSet
  rw [mem_prod_iff]
  rw [mem_prod_iff] at hRxSet
  constructor
  · exact (subset_def.mp hA) hRx.fst hRxSet.1
  · exact (subset_def.mp hB) hRx.snd hRxSet.2

end Set
end Aim
