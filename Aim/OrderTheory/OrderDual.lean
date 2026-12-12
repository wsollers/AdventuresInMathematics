/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.OrderRelations

/-!
# The Dual Order

The dual of an ordered type `X` has the same elements with the order turned
round: `a ≤ b` in the dual means `b ≤ a` in `X`. Davey and Priestley, 1.19.

The dual is how "by duality" is written as a proof. Turning the order round
exchanges upper bounds with lower bounds, greatest with least, supremum with
infimum, and maximal with minimal. A theorem about the lower side is the
theorem about the upper side, read in the dual:

```lean
lemma IsMinimal.eq_of_isLeast {X : Type u} [LE X]
  {S : Set X} {a b : X} (hb : IsMinimal S b) (ha : IsLeast S a) : b = a := by
  exact IsMaximal.eq_of_isGreatest (X := OrderDual X) hb ha
```

`(X := OrderDual X)` tells Lean to read the theorem in the dual. Lean unfolds
the definitions on both sides and finds the same proposition. This needs the
lower definition to be the upper definition with `≤` turned round, letter
for letter.

`OrderDual X` is a second name for the type `X`, not a new type, and Lean
sees through the name. So an element of `X` is accepted where an element of
`OrderDual X` is expected, with no warning, and a statement that mixes the
two can mean something other than what it reads.

**Rule of use.** Write `OrderDual X` only inside `(X := OrderDual X)` in a
proof. Do not give a variable in a statement the type `OrderDual X`.

A law of order holds in the dual when it holds in `X`. Each law has its own
instance below; a law not yet listed is added when a proof first needs it.
-/

namespace Aim

universe u

/-- The dual of `X`: the same elements, with the order turned round. -/
def OrderDual (X : Type u) : Type u :=
  X

/-- The order of the dual: `a ≤ b` in `OrderDual X` is `b ≤ a` in `X`. -/
instance {X : Type u} [LE X] : LE (OrderDual X) where
  le := fun a b => @LE.le X _ b a

/-- The dual of an antisymmetric order is antisymmetric. -/
instance {X : Type u} [LE X] [IsLEAntisymm X] : IsLEAntisymm (OrderDual X) where
  le_antisymm := by
    intro a b hab hba
    exact le_antisymm (F := X) hba hab

end Aim
