/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Laws of operations

Each algebraic law is its own `Prop`-valued class ("mixin"), at the notations
`+` and `*`. A law is an adjective applied to a type: `IsAddAssoc X` says
that addition on `X` is associative. A structure such as `Field` is a bundle
of these classes, and a lemma assumes only the laws it uses, so it is proved
once for every structure that has them.

A law that has a left and a right form is two classes, one for each side.
The two-sided law is having both classes; it is not a third class.

| Law | Left | Right |
|---|---|---|
| identity for `+` | `IsZeroAdd`: `0 + a = a` | `IsAddZero`: `a + 0 = a` |
| identity for `*` | `IsOneMul`: `1 * a = a` | `IsMulOne`: `a * 1 = a` |
| absorbing element | `IsZeroMul`: `0 * a = 0` | `IsMulZero`: `a * 0 = 0` |
| distributivity | `IsMulAdd`: `a * (b + c) = a * b + a * c` | `IsAddMul`: `(a + b) * c = a * c + b * c` |
| cancellation for `+` | `IsAddLeftCancel`: `a + b = a + c → b = c` | `IsAddRightCancel`: `b + a = c + a → b = c` |

The sides are separate because a system is given some and proves others, and
which is which depends on the system. A field is given `0 + a = a` and
proves `a + 0 = a` from commutativity. The natural numbers are given
`a + 0 = a`, as one of the two equations that define addition, and prove
`0 + a = a` by induction.

A class is named `Is` followed by the name of its law: the law `add_zero`
is the class `IsAddZero`.

This file states the laws and proves nothing. Where one law follows from
others, the theorem and the instance it gives are in
`Aim/Algebra/Theorems/`. For example `add_zero_of_add_comm` proves
`a + 0 = a` from `0 + a = a` and commutativity, and the instance after it
makes every commutative structure with a left identity an `IsAddZero`.
The short name `add_zero` is the law for any structure that has it.

This file imports nothing from the project. The natural numbers and the
field files can both import it without depending on each other.

The associativity and commutativity mixins are bridged to core Lean's
`Std.Associative` / `Std.Commutative` so that `ac_rfl` works.
-/

namespace Aim

universe u

-- ## Associativity and commutativity

/-- Associativity of addition. -/
class IsAddAssoc (X : Type u) [Add X] : Prop where
  add_assoc : ∀ a b c : X, a + b + c = a + (b + c)

/-- Commutativity of addition. -/
class IsAddComm (X : Type u) [Add X] : Prop where
  add_comm : ∀ a b : X, a + b = b + a

/-- Associativity of multiplication. -/
class IsMulAssoc (X : Type u) [Mul X] : Prop where
  mul_assoc : ∀ a b c : X, a * b * c = a * (b * c)

/-- Commutativity of multiplication. -/
class IsMulComm (X : Type u) [Mul X] : Prop where
  mul_comm : ∀ a b : X, a * b = b * a

-- ## Identity elements, one side each

/-- Zero is a left identity for addition. -/
class IsZeroAdd (X : Type u) [Zero X] [Add X] : Prop where
  zero_add : ∀ a : X, 0 + a = a

/-- Zero is a right identity for addition. -/
class IsAddZero (X : Type u) [Zero X] [Add X] : Prop where
  add_zero : ∀ a : X, a + 0 = a

/-- One is a left identity for multiplication. -/
class IsOneMul (X : Type u) [One X] [Mul X] : Prop where
  one_mul : ∀ a : X, 1 * a = a

/-- One is a right identity for multiplication. -/
class IsMulOne (X : Type u) [One X] [Mul X] : Prop where
  mul_one : ∀ a : X, a * 1 = a

/-- The additive and multiplicative identities are distinct. -/
class IsZeroNeOne (X : Type u) [Zero X] [One X] : Prop where
  zero_ne_one : (0 : X) ≠ 1

-- ## The absorbing element, one side each

/-- Zero is absorbing for multiplication on the left: zero times any element
is zero. -/
class IsZeroMul (X : Type u) [Zero X] [Mul X] : Prop where
  zero_mul : ∀ a : X, 0 * a = 0

/-- Zero is absorbing for multiplication on the right: any element times
zero is zero. -/
class IsMulZero (X : Type u) [Zero X] [Mul X] : Prop where
  mul_zero : ∀ a : X, a * 0 = 0

-- ## Inverses

/-- Negation supplies an additive inverse. -/
class IsAddNeg (X : Type u) [Zero X] [Add X] [Neg X] : Prop where
  add_neg : ∀ a : X, a + -a = 0

/-- Every nonzero element has a multiplicative inverse. -/
class IsMulInvCancel
    (X : Type u) [Zero X] [One X] [Mul X] [Inv X] : Prop where
  mul_inv_cancel : ∀ a : X, a ≠ 0 → a * a⁻¹ = 1

-- ## Distributivity, one side each

/-- Multiplication distributes over addition from the left. -/
class IsMulAdd (X : Type u) [Add X] [Mul X] : Prop where
  mul_add : ∀ a b c : X, a * (b + c) = a * b + a * c

/-- Multiplication distributes over addition from the right. -/
class IsAddMul (X : Type u) [Add X] [Mul X] : Prop where
  add_mul : ∀ a b c : X, (a + b) * c = a * c + b * c

-- ## Cancellation for addition, one side each
--
-- No inverse is mentioned. The natural numbers have cancellation and no
-- negation. A structure with negation proves cancellation from it.

/-- A summand on the left can be cancelled. -/
class IsAddLeftCancel (X : Type u) [Add X] : Prop where
  add_left_cancel : ∀ a b c : X, a + b = a + c → b = c

/-- A summand on the right can be cancelled. -/
class IsAddRightCancel (X : Type u) [Add X] : Prop where
  add_right_cancel : ∀ a b c : X, b + a = c + a → b = c

-- ## Bridges to core Lean
--
-- Core Lean's generic associativity and commutativity classes are what
-- `ac_rfl` looks for.

instance {X : Type u} [Add X] [IsAddAssoc X] :
    Std.Associative ((· + ·) : X → X → X) :=
  ⟨IsAddAssoc.add_assoc⟩

instance {X : Type u} [Add X] [IsAddComm X] :
    Std.Commutative ((· + ·) : X → X → X) :=
  ⟨IsAddComm.add_comm⟩

instance {X : Type u} [Mul X] [IsMulAssoc X] :
    Std.Associative ((· * ·) : X → X → X) :=
  ⟨IsMulAssoc.mul_assoc⟩

instance {X : Type u} [Mul X] [IsMulComm X] :
    Std.Commutative ((· * ·) : X → X → X) :=
  ⟨IsMulComm.mul_comm⟩

-- ## Subtraction and division as derived operations

/-- Subtraction is addition of the negation. -/
class IsSubEqAddNeg (X : Type u) [Add X] [Neg X] [Sub X] : Prop where
  sub_eq_add_neg : ∀ a b : X, a - b = a + -b

/-- Division is multiplication by the inverse. -/
class IsDivEqMulInv (X : Type u) [Mul X] [Inv X] [Div X] : Prop where
  div_eq_mul_inv : ∀ a b : X, a / b = a * b⁻¹

end Aim
