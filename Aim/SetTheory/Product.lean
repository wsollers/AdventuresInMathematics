import Aim.SetTheory.Set

/-!
# The product of two sets

The product of `A` and `B` is the set of ordered pairs `(x, y)` with `x ∈ A`
and `y ∈ B`. It is defined by set-builder, like every other set operation.

The two sets may have elements of different types. For `A : Set X` and
`B : Set Y` the product is a set of elements of the type `X × Y`, whose
elements are Lean's ordered pairs. For a pair `p`, the first term is `p.1`
and the second term is `p.2`, and `p` is `(p.1, p.2)`.

`×` is the product of two types. The product of two sets is written `×ˢ`.

Source: Feferman, *The Number Systems*, §2.3, (2:3-8) and (2:3-9), p. 38.
-/

namespace Aim

universe u v

variable {X : Type u} [SetModel X] {Y : Type v} [SetModel Y] [SetModel (X × Y)]

namespace Set

/-- The product of `A` and `B`: the set of ordered pairs `(x, y)` with
`x ∈ A` and `y ∈ B`. -/
def prod (A : Set X) (B : Set Y) : Set (X × Y) :=
  {p | p.1 ∈ A ∧ p.2 ∈ B}

end Set

/-- Product of sets: `A ×ˢ B` is `Set.prod A B`. It binds tighter than `∩`
and `∪`, so `A ×ˢ B ∩ R` is `(A ×ˢ B) ∩ R`. -/
scoped infixr:82 " ×ˢ " => Set.prod

end Aim
