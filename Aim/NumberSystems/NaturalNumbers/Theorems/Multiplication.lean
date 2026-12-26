import Aim.Algebra.Structures.Semiring
import Aim.NumberSystems.NaturalNumbers.Theorems.Addition
import Aim.NumberSystems.NaturalNumbers.Satisfies.AddCancelCommMonoid

/-!
# Multiplication on the natural numbers

Landau, *Foundations of Analysis*, Chapter I, §4, pp. 14–17, read for a
system whose first number is `0`.

The contract gives two equations for `*`, and in both the second factor
is the one that is taken apart:

* `a * 0 = 0` (`IsMulZero.mul_zero`);
* `a * succ b = a * b + a` (`NaturalNumbers.mul_succ`).

Everything in this file is proved from those two equations, the theorems
of `Theorems/Addition.lean` and induction. Nothing here uses how a system
of natural numbers is constructed, so each theorem holds for every
construction.

Each theorem assumes `[NaturalNumberMultiplication N]`, the multiplication
layer of the contract (`Interface/NaturalNumbers.lean`), and not the whole
contract. So nothing here uses the order. `NaturalNumbers N` extends that
class, so each theorem is true of every system of natural numbers.

The statements, in the order they are to be proved:

| Here | Statement | Landau |
|---|---|---|
| `zero_mul` | `0 * a = 0` | |
| `succ_mul` | `succ a * b = a * b + b` | |
| `mul_one` | `a * 1 = a` | |
| `one_mul` | `1 * a = a` | |
| `mul_comm` | `a * b = b * a` | Theorem 29 |
| `mul_add` | `a * (b + c) = a * b + a * c` | Theorem 30 |
| `add_mul` | `(a + b) * c = a * c + b * c` | |
| `mul_assoc` | `a * b * c = a * (b * c)` | Theorem 31 |
| `mul_left_cancel₀` | if `a ≠ 0` and `a * b = a * c` then `b = c` | Theorem 33, the part about `=` |
| `mul_right_cancel₀` | if `a ≠ 0` and `b * a = c * a` then `b = c` | the same, with the factors exchanged |

The first eight except `succ_mul` are laws of
`Aim/Algebra/Laws/Operation.lean`, and the instance that says so follows
the theorem. With the right absorbing law, which the contract gives, and
the laws of addition, they make the natural numbers a commutative
semiring. That certificate is the last declaration of this file. No field
is written in it: `CommSemiring` is a bundle of laws, and each is already
an instance.

| Law | Where it comes from |
|---|---|
| the laws of `AddCommMonoid` | `Satisfies/AddCancelCommMonoid.lean` |
| `IsMulAssoc` | `mul_assoc` |
| `IsOneMul` | `one_mul` |
| `IsMulOne` | `mul_one` |
| `IsMulComm` | `mul_comm` |
| `IsMulAdd` | `mul_add` |
| `IsAddMul` | `add_mul` |
| `IsZeroMul` | `zero_mul` |
| `IsMulZero` | the contract's equation `a * 0 = 0` |

Not in this file: Theorem 28 (there is exactly one operation satisfying
the two equations), and Theorems 32 to 36 (multiplication and `<`) apart from
the part of Theorem 33 about `=`.

The first eight statements, their proofs, the seven law instances and the
`CommSemiring` certificate are written. The two cancellation statements,
added on 26 December 2026, are exercises for the learner.

Throughout, `N` is a system of natural numbers and `a`, `b` and `c` are
elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The two equations with the first factor taken apart

/-- `0 * a = 0`: zero is a left absorbing element for multiplication. -/
theorem zero_mul {N : Type u} [NaturalNumberMultiplication N] (a : N) :
    0 * a = 0 := by
    refine zero_induction (fun a => (0 : N) * a = 0) ?_ ?_ a
    . -- zero
        rw [IsMulZero.mul_zero]
    . -- step
        intro n ih
        rw [mul_succ, ih, zero_add]

/-- Zero is a left absorbing element for multiplication, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsZeroMul N :=
    ⟨zero_mul⟩

/-- `succ a * b = a * b + b`: a successor in the first factor adds one more
copy of the second factor. -/
theorem succ_mul {N : Type u} [NaturalNumberMultiplication N] (a b : N) :
    succ a * b = a * b + b := by
    refine zero_induction (fun b => succ a * b = a * b + b) ?_ ?_ b
    · -- zero
        rw [IsMulZero.mul_zero, IsMulZero.mul_zero, zero_add]
    · -- step
        intro n ih
        calc
            succ a * succ n = succ a * n + succ a := mul_succ _ _
            _ = (a * n + n) + succ a := by rw [ih]
            _ = (a * n + a) + succ n := by
                rw [add_succ, add_succ]
                congr 1
                rw [add_assoc, add_assoc, add_comm n a]
            _ = a * succ n + succ n := by rw [mul_succ]

-- ## One

/-- `a * 1 = a`: one is a right identity for multiplication. -/
theorem mul_one {N : Type u} [NaturalNumberMultiplication N] (a : N) :
    a * 1 = a := by
    rw [one_eq_succ_zero, mul_succ, IsMulZero.mul_zero, zero_add]

/-- One is a right identity for multiplication, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsMulOne N :=
    ⟨mul_one⟩

/-- `1 * a = a`: one is a left identity for multiplication. -/
theorem one_mul {N : Type u} [NaturalNumberMultiplication N] (a : N) :
    1 * a = a := by
    refine zero_induction (fun a => 1 * a = a) ?_ ?_ a
    · -- zero
        rw [IsMulZero.mul_zero]
    · -- step
        intro n ih
        calc
            1 * succ n = 1 * n + 1 := mul_succ _ _
            _ = n + 1 := by rw [ih]
            _ = succ n := by rw [one_eq_succ_zero, add_succ, IsAddZero.add_zero]

/-- One is a left identity for multiplication, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsOneMul N :=
    ⟨one_mul⟩

-- ## Commutativity, distributivity and associativity

/-- **Theorem 29.** Multiplication is commutative. -/
theorem mul_comm {N : Type u} [NaturalNumberMultiplication N] (a b : N) :
    a * b = b * a := by
    refine zero_induction (fun b => a * b = b * a) ?_ ?_ b
    · -- zero
        rw [IsMulZero.mul_zero, zero_mul]
    · -- step
        intro n ih
        calc
            a * succ n = a * n + a := mul_succ _ _
            _ = n * a + a := by rw [ih]
            _ = succ n * a := (succ_mul n a).symm

/-- Multiplication is commutative, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsMulComm N :=
    ⟨mul_comm⟩

/-- **Theorem 30.** Multiplication distributes over addition, with the sum
as the second factor. -/
theorem mul_add {N : Type u} [NaturalNumberMultiplication N] (a b c : N) :
    a * (b + c) = a * b + a * c := by
    refine zero_induction (fun c => a * (b + c) = a * b + a * c) ?_ ?_ c
    · -- zero
        rw [IsAddZero.add_zero, IsMulZero.mul_zero, IsAddZero.add_zero]
    · -- step
        intro n ih
        rw [add_succ, mul_succ, ih, mul_succ, add_assoc]

/-- Multiplication distributes over addition from the left, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsMulAdd N :=
    ⟨mul_add⟩

/-- Multiplication distributes over addition, with the sum as the first
factor. -/
theorem add_mul {N : Type u} [NaturalNumberMultiplication N] (a b c : N) :
    (a + b) * c = a * c + b * c := by
    calc
        (a + b) * c = c * (a + b) := mul_comm _ _
        _ = c * a + c * b := mul_add c a b
        _ = a * c + b * c := by rw [mul_comm c a, mul_comm c b]

/-- Multiplication distributes over addition from the right, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsAddMul N :=
    ⟨add_mul⟩

/-- **Theorem 31.** Multiplication is associative. -/
theorem mul_assoc {N : Type u} [NaturalNumberMultiplication N] (a b c : N) :
    a * b * c = a * (b * c) := by
    refine zero_induction (fun c => a * b * c = a * (b * c)) ?_ ?_ c
    · -- zero
        rw [IsMulZero.mul_zero, IsMulZero.mul_zero, IsMulZero.mul_zero]
    · -- step
        intro n ih
        calc
            (a * b) * succ n = (a * b) * n + a * b := mul_succ _ _
            _ = a * (b * n) + a * b := by rw [ih]
            _ = a * (b * n + b) := by rw [mul_add]
            _ = a * (b * succ n) := by rw [mul_succ]

/-- Multiplication is associative, as a law. -/
instance {N : Type u} [NaturalNumberMultiplication N] : IsMulAssoc N :=
    ⟨mul_assoc⟩

-- ## Cancellation

/-- **Theorem 33**, the part about `=`. A nonzero factor on the left can be
cancelled. Landau's numbers start at `1`, so he needs no condition. Here `0`
must be excluded, because `0 * b = 0 * c` for all `b` and `c`. -/
theorem mul_left_cancel₀ {N : Type u} [NaturalNumberMultiplication N] (a b c : N) :
    a ≠ 0 → a * b = a * c → b = c := by
    sorry

/-- A nonzero factor on the right can be cancelled. -/
theorem mul_right_cancel₀ {N : Type u} [NaturalNumberMultiplication N] (a b c : N) :
    a ≠ 0 → b * a = c * a → b = c := by
    sorry

-- ## The certificate

/-- Any system of natural numbers is a commutative semiring. -/
instance {N : Type u} [NaturalNumberMultiplication N] : CommSemiring N :=
    { }

end NaturalNumbers
end Aim
