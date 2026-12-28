/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Structures.Field

/-!
# The positive cone

A second basis for the adjective "ordered". Instead of starting from a
relation `≤`, start from a set `P` of elements called positive, closed under
`+` and `*`, such that every element is exactly one of: in `P`, zero, or the
negative of an element of `P`. The order is then defined from `P`:

  a < b  :⟺  b - a ∈ P

`OrderedField` stays the contract that the rest of the project uses. This
file holds the definitions of the other basis. The statements that connect
the two are in `Theorems/PositiveCone.lean`.

The cone needs negation, so it does not apply to the natural numbers. The
laws in `Laws/Ordered.lean` do.

A field bundled with a positive cone is the class `OrderedFieldCone`, in
`Structures/OrderedFieldPresentations.lean`, beside the presentations by `<`
and by `≤`. Its certificate, that it is an `OrderedField`, is part 5 of
`Theorems/PositiveCone.lean`; it needs classical logic to decide `≤`.
-/

namespace Aim

universe u

-- ## The laws of a positive cone

/-- `P` is a positive cone: it is closed under addition and multiplication,
and every element is exactly one of positive, zero, or the negative of a
positive element.

The last condition is split into three small laws. Together they say that,
for every `a`, exactly one of `a ∈ P`, `a = 0`, `-a ∈ P` holds; that
statement is `IsPositiveCone.trichotomy`. -/
structure IsPositiveCone {X : Type u} [SetModel X] [Zero X] [Add X] [Mul X] [Neg X]
    (P : Set X) : Prop where
  /-- The sum of two elements of `P` is in `P`. -/
  add_mem : ∀ a b : X, a ∈ P → b ∈ P → a + b ∈ P
  /-- The product of two elements of `P` is in `P`. -/
  mul_mem : ∀ a b : X, a ∈ P → b ∈ P → a * b ∈ P
  /-- Zero is not in `P`. -/
  zero_notMem : (0 : X) ∉ P
  /-- An element and its negative are not both in `P`. -/
  neg_notMem : ∀ a : X, a ∈ P → -a ∉ P
  /-- A nonzero element is in `P` or its negative is. -/
  mem_or_neg_mem : ∀ a : X, a ≠ 0 → a ∈ P ∨ -a ∈ P

-- ## The order defined by a set

/-- The strict order defined by `P`: `a` is less than `b` when `b - a` is in `P`.

  ConeLT P a b  :⟺  b - a ∈ P -/
def ConeLT {F : Type u} [SetModel F] [Field F]
    (P : Set F) (a b : F) : Prop :=
  b - a ∈ P

/-- The order defined by `P`: `a` is at most `b` when `a` is less than `b` or
equal to it.

  ConeLE P a b  :⟺  ConeLT P a b ∨ a = b -/
def ConeLE {F : Type u} [SetModel F] [Field F]
    (P : Set F) (a b : F) : Prop :=
  ConeLT P a b ∨ a = b

-- ## The positive elements of an ordered type

/-- The set of positive elements.

  positiveCone X  :=  { x : X | 0 < x } -/
def positiveCone (X : Type u) [SetModel X] [Zero X] [LT X] : Set X :=
  {x | 0 < x}

end Aim
