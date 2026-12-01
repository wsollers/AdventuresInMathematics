import Aim.SetTheory.Theorems.Subset
import Aim.SetTheory.Interface.Product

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

/-- A pair `(x, y)` belongs to the product of `A` and `B` exactly when `x`
belongs to `A` and `y` belongs to `B`. Feferman (2:3-8).

For a pair `p` that is not written out, use `x := p.1` and `y := p.2`. -/
theorem mem_prod_iff {X : Type u} {Y : Type v} {A : Set X} {B : Set Y}
    {x : X} {y : Y} :
    (x, y) ∈ A ×ˢ B ↔ x ∈ A ∧ y ∈ B := by
  sorry

/-- The product is monotone in both sets: if `A ⊆ A'` and `B ⊆ B'` then
`A ×ˢ B ⊆ A' ×ˢ B'`. Feferman (2:3-14). -/
theorem prod_subset_prod {X : Type u} {Y : Type v} {A A' : Set X} {B B' : Set Y}
    (hA : A ⊆ A') (hB : B ⊆ B') :
    A ×ˢ B ⊆ A' ×ˢ B' := by
  sorry

end Set
end Aim
