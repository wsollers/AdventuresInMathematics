/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Laws of operations

This file states each law twice.

* **For any operation.** `BinaryOperation X` is the type of binary
  operations on `X`, and a law is a statement about one operation:
  `op.Associative`, `op.IsIdentity e`. This is the textbook definition, and
  it is the same statement for `+`, for `*` and for any other operation.
* **At the notations `+` and `*`.** `IsAddAssoc X` is a class, so that Lean
  finds the law by itself and a proof can rewrite with `add_assoc`.

`addition X` and `multiplication X`, at the end of the file, are the
operations written `+` and `*`. Each class says the general law of one of
them, and `Aim/Algebra/Theorems/BinaryOperation.lean` proves that, class by
class. Proofs cite the class laws (`add_zero`, `mul_one`): `rw` does not
find a general law in a goal written with `+`.

| General law | Meaning |
|---|---|
| `op.Associative` | `op (op a b) c = op a (op b c)` |
| `op.Commutative` | `op a b = op b a` |
| `op.IsLeftIdentity e`, `op.IsRightIdentity e`, `op.IsIdentity e` | `op e a = a`; `op a e = a`; both |
| `op.HasIdentity` | some `e` is an identity |
| `op.IsLeftAbsorbing z`, `op.IsRightAbsorbing z`, `op.IsAbsorbing z` | `op z a = z`; `op a z = z`; both |
| `mul.LeftDistributiveOver add`, `mul.RightDistributiveOver add`, `mul.DistributiveOver add` | `mul a (add b c) = add (mul a b) (mul a c)`; `mul (add a b) c = add (mul a c) (mul b c)`; both |

The inverse and cancellation laws of the design are not written for a
general operation yet. The design is
`architecture/relations-functions-maps.md`, section "Operations".

## The classes

Each algebraic law is its own `Prop`-valued class ("mixin"), at the notations
`+` and `*`. A law is an adjective applied to a type: `IsAddAssoc X` says
that addition on `X` is associative. A structure such as `Field` is a bundle
of these classes, and a lemma assumes only the laws it uses, so it is proved
once for every structure that has them.

A law that has a left and a right form is two classes, one for each side.
The two-sided law is having both. Where it is written, it is a class that
extends the two sides and has no law of its own, so nothing is proved for
it: a noun names it (`AddMonoid` extends `IsAddIdentity`), and a lemma
assumes only the side it uses.

| Law | Left | Right | Two-sided |
|---|---|---|---|
| identity for `+` | `IsZeroAdd`: `0 + a = a` | `IsAddZero`: `a + 0 = a` | `IsAddIdentity` |
| identity for `*` | `IsOneMul`: `1 * a = a` | `IsMulOne`: `a * 1 = a` | `IsMulIdentity` |
| absorbing element | `IsZeroMul`: `0 * a = 0` | `IsMulZero`: `a * 0 = 0` | `IsMulAbsorbing` |
| distributivity | `IsMulAdd`: `a * (b + c) = a * b + a * c` | `IsAddMul`: `(a + b) * c = a * c + b * c` | `IsDistrib` |
| cancellation for `+` | `IsAddLeftCancel`: `a + b = a + c → b = c` | `IsAddRightCancel`: `b + a = c + a → b = c` | `IsCancellable` |
| inverse for `+` | `IsNegAddCancel`: `-a + a = 0` | `IsAddNegCancel`: `a + -a = 0` | `IsAddInverse` |
| inverse for `*`, of every element | `IsInvMul`: `a⁻¹ * a = 1` | `IsMulInv`: `a * a⁻¹ = 1` | `IsMulInverse` |

`IsAddIdentity` and `IsMulIdentity` are one law, `op.IsIdentity e`, said of
two operations: of `addition X` with `0`, and of `multiplication X` with
`1`. `Aim/Algebra/Theorems/BinaryOperation.lean` proves that
(`isAddIdentity_iff`, `isMulIdentity_iff`), and the same for
`IsMulAbsorbing` (`op.IsAbsorbing z`) and `IsDistrib`
(`mul.DistributiveOver add`). The inverse and cancellation laws have no
general form written yet, so `IsAddInverse`, `IsMulInverse` and
`IsCancellable` have no such theorem.

`Field` lists one side of each law and proves the other from
commutativity, so it extends none of the two-sided classes.

The sides are separate because a system is given some and proves others, and
which is which depends on the system. A field is given `0 + a = a` and
proves `a + 0 = a` from commutativity. The natural numbers are given
`a + 0 = a`, as one of the two equations that define addition, and prove
`0 + a = a` by induction.

A class is named `Is` followed by the name of its law: the law `add_zero`
is the class `IsAddZero`.

For the inverse of `+` the law has Mathlib's name, so the class field, the
short name in `Aim/Algebra/Theorems/Operation.lean` and Mathlib's lemma are
one name: `IsAddNegCancel` holds `add_neg_cancel` and `IsNegAddCancel`
holds `neg_add_cancel`. Until 15 December 2026 these were `IsAddNeg` with
`add_neg` and `IsNegAdd` with `neg_add`.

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

-- ## A binary operation and its laws

/-- A binary operation on `X`: a function that takes two elements of `X`
and gives an element of `X`.

It is an abbreviation, so nothing is wrapped: `fun a b => a + b` already is
a binary operation. -/
abbrev BinaryOperation (X : Type u) : Type u := X → X → X

namespace BinaryOperation

/-- The operation is associative: `op (op a b) c = op a (op b c)`. -/
def Associative {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b c : X, op (op a b) c = op a (op b c)

/-- The operation is commutative: `op a b = op b a`. -/
def Commutative {X : Type u} (op : BinaryOperation X) : Prop :=
  ∀ a b : X, op a b = op b a

/-- `e` is a left identity of the operation: `op e a = a` for every `a`. -/
def IsLeftIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  ∀ a : X, op e a = a

/-- `e` is a right identity of the operation: `op a e = a` for every `a`. -/
def IsRightIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  ∀ a : X, op a e = a

/-- `e` is an identity of the operation: a left identity and a right
identity. -/
def IsIdentity {X : Type u} (op : BinaryOperation X) (e : X) : Prop :=
  op.IsLeftIdentity e ∧ op.IsRightIdentity e

/-- The operation has an identity. -/
def HasIdentity {X : Type u} (op : BinaryOperation X) : Prop :=
  ∃ e : X, op.IsIdentity e

/-- `z` is a left absorbing element of the operation: `op z a = z` for
every `a`. -/
def IsLeftAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  ∀ a : X, op z a = z

/-- `z` is a right absorbing element of the operation: `op a z = z` for
every `a`. -/
def IsRightAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  ∀ a : X, op a z = z

/-- `z` is an absorbing element of the operation: a left absorbing element
and a right absorbing element. -/
def IsAbsorbing {X : Type u} (op : BinaryOperation X) (z : X) : Prop :=
  op.IsLeftAbsorbing z ∧ op.IsRightAbsorbing z

/-- `mul` distributes over `add` from the left:
`mul a (add b c) = add (mul a b) (mul a c)`. -/
def LeftDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  ∀ a b c : X, mul a (add b c) = add (mul a b) (mul a c)

/-- `mul` distributes over `add` from the right:
`mul (add a b) c = add (mul a c) (mul b c)`. -/
def RightDistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  ∀ a b c : X, mul (add a b) c = add (mul a c) (mul b c)

/-- `mul` distributes over `add`: from the left and from the right. -/
def DistributiveOver {X : Type u} (mul add : BinaryOperation X) : Prop :=
  mul.LeftDistributiveOver add ∧ mul.RightDistributiveOver add

end BinaryOperation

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

-- ## Identity elements: each side, and both
--
-- `IsAddIdentity` and `IsMulIdentity` are the two-sided laws. Neither has a
-- law of its own: each is the left law and the right law together.

/-- Zero is a left identity for addition. -/
class IsZeroAdd (X : Type u) [Zero X] [Add X] : Prop where
  zero_add : ∀ a : X, 0 + a = a

/-- Zero is a right identity for addition. -/
class IsAddZero (X : Type u) [Zero X] [Add X] : Prop where
  add_zero : ∀ a : X, a + 0 = a

/-- Zero is an identity for addition, on the left and on the right. -/
class IsAddIdentity (X : Type u) [Zero X] [Add X] : Prop extends
    IsZeroAdd X, IsAddZero X

/-- One is a left identity for multiplication. -/
class IsOneMul (X : Type u) [One X] [Mul X] : Prop where
  one_mul : ∀ a : X, 1 * a = a

/-- One is a right identity for multiplication. -/
class IsMulOne (X : Type u) [One X] [Mul X] : Prop where
  mul_one : ∀ a : X, a * 1 = a

/-- One is an identity for multiplication, on the left and on the right. -/
class IsMulIdentity (X : Type u) [One X] [Mul X] : Prop extends
    IsOneMul X, IsMulOne X

/-- The additive and multiplicative identities are distinct. -/
class IsZeroNeOne (X : Type u) [Zero X] [One X] : Prop where
  zero_ne_one : (0 : X) ≠ 1

-- ## The absorbing element: each side, and both

/-- Zero is absorbing for multiplication on the left: zero times any element
is zero. -/
class IsZeroMul (X : Type u) [Zero X] [Mul X] : Prop where
  zero_mul : ∀ a : X, 0 * a = 0

/-- Zero is absorbing for multiplication on the right: any element times
zero is zero. -/
class IsMulZero (X : Type u) [Zero X] [Mul X] : Prop where
  mul_zero : ∀ a : X, a * 0 = 0

/-- Zero is absorbing for multiplication, on the left and on the right. -/
class IsMulAbsorbing (X : Type u) [Zero X] [Mul X] : Prop extends
    IsZeroMul X, IsMulZero X

-- ## Inverses

/-- Negation supplies an additive inverse, on the right. The law is
Mathlib's `add_neg_cancel`. -/
class IsAddNegCancel (X : Type u) [Zero X] [Add X] [Neg X] : Prop where
  add_neg_cancel : ∀ a : X, a + -a = 0

/-- Negation supplies an additive inverse, on the left. The law is
Mathlib's `neg_add_cancel`. -/
class IsNegAddCancel (X : Type u) [Zero X] [Add X] [Neg X] : Prop where
  neg_add_cancel : ∀ a : X, -a + a = 0

/-- Negation supplies an additive inverse, on the left and on the right. -/
class IsAddInverse (X : Type u) [Zero X] [Add X] [Neg X] : Prop extends
    IsNegAddCancel X, IsAddNegCancel X

/-- Every nonzero element has a multiplicative inverse. This is the inverse
of a field, where `0` has none. -/
class IsMulInvCancel
    (X : Type u) [Zero X] [One X] [Mul X] [Inv X] : Prop where
  mul_inv_cancel : ∀ a : X, a ≠ 0 → a * a⁻¹ = 1

/-- Every element has a multiplicative inverse, on the right. This is the
inverse of a group written with `*`. No zero is mentioned. -/
class IsMulInv (X : Type u) [One X] [Mul X] [Inv X] : Prop where
  mul_inv : ∀ a : X, a * a⁻¹ = 1

/-- Every element has a multiplicative inverse, on the left. -/
class IsInvMul (X : Type u) [One X] [Mul X] [Inv X] : Prop where
  inv_mul : ∀ a : X, a⁻¹ * a = 1

/-- Every element has a multiplicative inverse, on the left and on the
right. This is the inverse of a group written with `*`. -/
class IsMulInverse (X : Type u) [One X] [Mul X] [Inv X] : Prop extends
    IsInvMul X, IsMulInv X

-- ## Distributivity: each side, and both

/-- Multiplication distributes over addition from the left. -/
class IsMulAdd (X : Type u) [Add X] [Mul X] : Prop where
  mul_add : ∀ a b c : X, a * (b + c) = a * b + a * c

/-- Multiplication distributes over addition from the right. -/
class IsAddMul (X : Type u) [Add X] [Mul X] : Prop where
  add_mul : ∀ a b c : X, (a + b) * c = a * c + b * c

/-- Multiplication distributes over addition, from the left and from the
right. -/
class IsDistrib (X : Type u) [Add X] [Mul X] : Prop extends
    IsMulAdd X, IsAddMul X

-- ## Cancellation for addition: each side, and both
--
-- No inverse is mentioned. The natural numbers have cancellation and no
-- negation. A structure with negation proves cancellation from it.
--
-- `IsCancellable` is the two-sided law. It has no law of its own: it is the
-- left law and the right law together. A noun names it; a lemma assumes
-- only the side it uses, and Lean finds that side from the two-sided law.

/-- A summand on the left can be cancelled. -/
class IsAddLeftCancel (X : Type u) [Add X] : Prop where
  add_left_cancel : ∀ a b c : X, a + b = a + c → b = c

/-- A summand on the right can be cancelled. -/
class IsAddRightCancel (X : Type u) [Add X] : Prop where
  add_right_cancel : ∀ a b c : X, b + a = c + a → b = c

/-- Addition is cancellative on both the left and the right. -/
class IsCancellable (X : Type u) [Add X] : Prop extends
    IsAddLeftCancel X, IsAddRightCancel X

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

-- ## Addition and multiplication as binary operations

/-- The addition of `X`: the binary operation written `+`.

An addition on `X` is a binary operation on `X` that is written `+`. Lean's
class `Add X` supplies it; this names it, so that a general law can be said
of it: `(addition X).Associative`. -/
def addition (X : Type u) [Add X] : BinaryOperation X :=
  fun a b => a + b

/-- The multiplication of `X`: the binary operation written `*`. -/
def multiplication (X : Type u) [Mul X] : BinaryOperation X :=
  fun a b => a * b

end Aim
