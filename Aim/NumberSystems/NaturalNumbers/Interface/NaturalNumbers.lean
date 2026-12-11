import Aim.PeanoSystem.Interface.PeanoSystem
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Numerals
import Aim.OrderTheory.OrderRelations

/-!
# The natural-number contract

The natural numbers are a Peano system whose base element is written `0`,
with an addition, a multiplication, an exponentiation and an order. The class
`NaturalNumbers` is the contract: what a construction must supply and
prove to be the natural numbers.

The contract is built in four layers, each a class that extends the one
before it:

| Class | Extends | Adds |
|---|---|---|
| `NaturalNumberAddition N` | `PeanoSystem N`, `Add N` | the two equations that define `+` |
| `NaturalNumberMultiplication N` | `NaturalNumberAddition N`, `Mul N` | the two equations that define `*` |
| `NaturalNumberExponentiation N` | `NaturalNumberMultiplication N`, `Pow N N` | the two equations that define `^` |
| `NaturalNumbers N` | `NaturalNumberExponentiation N`, `LE N`, `LT N`, `LEDecidable N` | the two statements that define `≤` and `<` |

A construction gives one certificate, for `NaturalNumbers`, and writes its
fields in one list as before. Whoever assumes `[NaturalNumbers N]` has
every layer. A theorem is stated on the lowest layer it uses: the laws of
addition assume `[NaturalNumberAddition N]`, which shows that they use
nothing about `*` or the order.

The layers are a chain and not independent pieces. The equation
`a * succ b = a * b + a` mentions `+`, the equation
`a ^ succ b = a ^ b * a` mentions `*`, and the order is defined from `+`,
so each operation sits above the one before it. The order uses nothing
about `*` or `^`; it is the last layer because it is the last class.

A construction supplies

* the base and the successor, with the three Peano axioms (`PeanoSystem`);
* `+`, with the two equations that define it:
  `a + 0 = a` and `a + succ b = succ (a + b)`;
* `*`, with the two equations that define it:
  `a * 0 = 0` and `a * succ b = a * b + a`;
* `^`, with the two equations that define it:
  `a ^ 0 = 1` and `a ^ succ b = a ^ b * a`;
* `≤` and `<`, with the statement that defines each:
  `a ≤ b` exactly when `b = a + d` for some `d`, and
  `a < b` exactly when `a ≤ b` and not `b ≤ a`;
* a decision of `a ≤ b` for each `a` and `b`.

Nothing else is asked. Every other fact about `+`, `*`, `^` and the order
(associativity, commutativity, the other identity, cancellation,
distributivity, the laws of exponents, that `≤` is a total order, that
adding keeps `≤`) is a theorem proved once from this contract, and is then
true of every construction.

The two equations determine the operation: any operation satisfying them is
equal to `+`. Landau proves that such an operation exists and that there is
only one (Theorem 4 for `+`, Theorem 28 for `*`). Here the construction
supplies the operation, so that it can be computed, and Landau's theorem is
proved about it.

The order is carried in the same way. Landau defines `<` from `+`
(Definitions 2 and 3: `x < y` means `y = x + v` for some `v`). Here the
construction supplies `≤` and `<` and proves that they are the relations
so defined. The two statements determine the order: any two orders
satisfying them hold of the same pairs. A construction can then supply an
order that computes, and the decision of `a ≤ b` is what lets `if a ≤ b`,
`max` and `min` be written for any system of natural numbers. The decision
is data and not a statement, like `+`.

Inside the class the base is written `PeanoSystem.base`, because the
numeral `0` is declared after the class. The equations `add_base` and
`mul_base` are restated with `0` below, as the laws `IsAddZero` and
`IsMulZero` of `Aim/Algebra/Laws/Operation.lean`. Cite them as
`IsAddZero.add_zero` and `IsMulZero.mul_zero`. The equation `pow_base`
reads `a ^ base = succ base`, because `1` is declared after the class
too. It is restated below as `NaturalNumbers.pow_zero`, `a ^ 0 = 1`;
there is no general law to make it an instance of.

The six equations are fields of the three lower classes. They are also
given the names `NaturalNumbers.add_base`, `NaturalNumbers.add_succ`,
`NaturalNumbers.mul_base`, `NaturalNumbers.mul_succ`,
`NaturalNumbers.pow_base` and `NaturalNumbers.pow_succ`, so a proof in the
namespace `NaturalNumbers` cites `add_succ` as before.

The exponent of `^` here is an element of `N`. With
`Aim/Borrowed/Power.lean` imported there is a second power, whose exponent
is an element of Lean's `Nat`, and a literal exponent is read as Lean's:
for `a : N`, `a ^ 2` is the borrowed power. Write `a ^ (2 : N)` for this
one.

The two names `0` and `1` are given here, once, for every construction. A
construction supplies the base and the successor and no numeral. `0` is
the base and `1` is `succ 0`. Every larger numeral then has its meaning
from `Aim/Algebra/Numerals.lean`: `4` is `1 + 1 + 1 + 1`. So `m + 4 = n`
can be written for elements `m` and `n` of any system of natural numbers.

Reading: Landau, *Foundations of Analysis*, Chapter I. Landau's natural
numbers start at 1, and his equations are `x + 1 = x'` and `x · 1 = x`; see
`Aim/NumberSystems/READINGS.MD` and `architecture/natural-numbers.md`,
"Base 0: what changes in Landau's chapter". Exponentiation is not in
Landau's Chapter I.
-/

namespace Aim

universe u

/-- A Peano system with its addition: `+` and the two equations that
define it. The base is the zero of this addition, so this class is for a
system whose first number is `0`. -/
class NaturalNumberAddition (N : Type u) extends PeanoSystem N, Add N where
  /-- Adding the base changes nothing: `a + 0 = a`. -/
  add_base : ∀ a : N, a + base = a
  /-- Adding a successor: `a + succ b = succ (a + b)`. -/
  add_succ : ∀ a b : N, a + succ b = succ (a + b)

/-- A Peano system with its addition and its multiplication: `*` and the
two equations that define it. The second equation mentions `+`, so this
class extends `NaturalNumberAddition`. -/
class NaturalNumberMultiplication (N : Type u)
    extends NaturalNumberAddition N, Mul N where
  /-- Multiplying by the base gives the base: `a * 0 = 0`. -/
  mul_base : ∀ a : N, a * base = base
  /-- Multiplying by a successor: `a * succ b = a * b + a`. -/
  mul_succ : ∀ a b : N, a * succ b = a * b + a

/-- A Peano system with its addition, its multiplication and its
exponentiation: `^` and the two equations that define it. The exponent is
an element of `N`. The second equation mentions `*`, so this class extends
`NaturalNumberMultiplication`. -/
class NaturalNumberExponentiation (N : Type u)
    extends NaturalNumberMultiplication N, Pow N N where
  /-- A power with exponent the base is the successor of the base:
  `a ^ 0 = 1`. -/
  pow_base : ∀ a : N, a ^ base = succ base
  /-- A power with a successor as exponent: `a ^ succ b = a ^ b * a`. -/
  pow_succ : ∀ a b : N, a ^ succ b = a ^ b * a

/-- The natural-number contract: a Peano system with an addition, a
multiplication and an exponentiation, each defined by two equations, and
an order defined from the addition. -/
class NaturalNumbers (N : Type u)
    extends NaturalNumberExponentiation N, LE N, LT N, LEDecidable N where
  /-- `a ≤ b` exactly when something added to `a` gives `b`. -/
  le_iff_exists_add : ∀ a b : N, a ≤ b ↔ ∃ d : N, b = a + d
  /-- `a < b` exactly when `a ≤ b` and not `b ≤ a`. -/
  lt_iff_le_not_le : ∀ a b : N, a < b ↔ a ≤ b ∧ ¬b ≤ a

namespace NaturalNumbers

-- ## The six equations, cited from this namespace
--
-- `add_base` and `add_succ` are fields of `NaturalNumberAddition`,
-- `mul_base` and `mul_succ` are fields of `NaturalNumberMultiplication`,
-- and `pow_base` and `pow_succ` are fields of
-- `NaturalNumberExponentiation`. These lines give each the name it has in
-- this namespace.

export NaturalNumberAddition (add_base add_succ)
export NaturalNumberMultiplication (mul_base mul_succ)
export NaturalNumberExponentiation (pow_base pow_succ)

-- ## The base is written `0`
--
-- `0`, `1` and the right identity are declared on the addition layer:
-- none of them uses `*` or the order.

/-- The base element is written `0`. -/
instance {N : Type u} [NaturalNumberAddition N] : Zero N :=
  ⟨PeanoSystem.base⟩

/-- `0` is the base element of the underlying Peano system. -/
theorem zero_eq_base {N : Type u} [NaturalNumberAddition N] :
    (0 : N) = PeanoSystem.base := by
  rfl

/-- Zero is not a successor. -/
theorem zero_not_succ {N : Type u} [NaturalNumberAddition N] (n : N) :
    (0 : N) ≠ succ n := by
  show PeanoSystem.base ≠ succ n
  exact PeanoSystem.base_not_succ n

/-- Induction, stated with `0`. -/
theorem zero_induction {N : Type u} [NaturalNumberAddition N] (P : N → Prop)
    (zero : P 0) (step : ∀ n, P n → P (succ n)) : ∀ n, P n := by
  apply PeanoSystem.induction P
  · show P PeanoSystem.base
    exact zero
  · exact step

-- ## The successor of zero is written `1`

/-- The successor of zero is written `1`. -/
instance {N : Type u} [NaturalNumberAddition N] : One N :=
  ⟨succ 0⟩

/-- `1` is the successor of `0`. -/
theorem one_eq_succ_zero {N : Type u} [NaturalNumberAddition N] :
    (1 : N) = succ 0 := by
  rfl

-- ## The defining statements as laws
--
-- The two equations that mention the base are general laws: `0` is a right
-- identity for `+` and is absorbing on the right for `*`. The statement
-- that defines `<` is the law that ties `<` to `≤` in a preorder. The
-- equation of `^` that mentions the base is no general law; it is restated
-- as a theorem.

/-- `a + 0 = a`: zero is a right identity for addition. This is the
equation `add_base` of the contract. -/
instance {N : Type u} [NaturalNumberAddition N] : IsAddZero N :=
  ⟨add_base⟩

/-- `a * 0 = 0`: zero is absorbing for multiplication on the right. This is
the equation `mul_base` of the contract. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsMulZero N :=
  ⟨mul_base⟩

/-- `a ^ 0 = 1`: a power with exponent zero is one. This is the equation
`pow_base` of the contract, written with `0` and `1`. -/
theorem pow_zero {N : Type u} [NaturalNumberExponentiation N] (a : N) :
    a ^ (0 : N) = 1 := by
  exact pow_base a

/-- `a < b` exactly when `a ≤ b` and not `b ≤ a`. This is the statement
`lt_iff_le_not_le` of the contract. -/
instance {N : Type u} [NaturalNumbers N] : IsLTIffLENotLE N :=
  ⟨lt_iff_le_not_le⟩

end NaturalNumbers

end Aim
