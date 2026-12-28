import Aim.NumberSystems.NaturalNumbers.Theorems.Axioms

/-!
# Addition on the natural numbers

Landau, *Foundations of Analysis*, Chapter I, §2, pp. 3–8, read for a
system whose first number is `0`.

The contract gives two equations for `+`, and in both the second summand
is the one that is taken apart:

* `a + 0 = a` (`IsAddZero.add_zero`);
* `a + succ b = succ (a + b)` (`NaturalNumbers.add_succ`).

Everything in this file is proved from those two equations and induction.
Nothing here uses how a system of natural numbers is constructed, so each
theorem holds for every construction.

Each theorem assumes `[NaturalNumberAddition N]`, the addition layer of
the contract (`Interface/NaturalNumbers.lean`), and not the whole
contract. So nothing here uses `*` or the order. `NaturalNumbers N`
extends that class, so each theorem is true of every system of natural
numbers and is cited as before, for example `NaturalNumbers.add_comm`.

| Here | Statement | Landau |
|---|---|---|
| `zero_add` | `0 + a = a` | what the proof of Theorem 6 takes from the construction in Theorem 4; his form is `1 + y = y'` |
| `succ_add` | `succ a + b = succ (a + b)` | the same; his form is `x' + y = (x + y)'` |
| `add_assoc` | `a + b + c = a + (b + c)` | Theorem 5 |
| `add_comm` | `a + b = b + a` | Theorem 6 |
| `add_left_cancel` | if `a + b = a + c` then `b = c` | Theorem 8, which says the same with `≠`: if `y ≠ z` then `x + y ≠ x + z` |
| `add_right_cancel` | if `b + a = c + a` then `b = c` | Theorem 8 with the summands exchanged |

Each of these except `succ_add` is one of the laws of
`Aim/Algebra/Laws/Operation.lean`, and the instance that says so follows
the theorem. With the right identity, which the contract gives, they make
the natural numbers a commutative monoid with cancellation:
`Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean`.

`AdditionCharacterization.lean` states the existence and uniqueness parts of
Theorem 4. Theorem 7 and Theorem 9 are outside this file.

Statements are exercises for the learner.

Throughout, `N` is a system of natural numbers and `a`, `b` and `c` are
elements of `N`.
-/

namespace Aim
namespace NaturalNumbers

universe u

-- ## The two equations with the first summand taken apart

/-- `0 + a = a`: zero is a left identity for addition. -/
theorem zero_add {N : Type u} [NaturalNumberAddition N] (a : N) :
    0 + a = a := by
  refine zero_induction (fun a => (0 : N) + a = a) ?_ ?_ a
  . -- zero
    rw [IsAddZero.add_zero]
  . -- step
    intro n ih
    have h := congrArg succ ih
    rw [← add_succ] at h
    exact h

/-- Zero is a left identity for addition, as a law. -/
instance {N : Type u} [NaturalNumberAddition N] : IsZeroAdd N :=
  ⟨zero_add⟩

/-- `succ a + b = succ (a + b)`: a successor in the first summand moves
outside the sum. -/
theorem succ_add {N : Type u} [NaturalNumberAddition N] (a b : N) :
    succ a + b = succ (a + b) := by
  refine zero_induction (fun b => succ a + b = succ (a + b)) ?_ ?_ b
  · -- zero
    rw [IsAddZero.add_zero (succ a)]
    rw [IsAddZero.add_zero a]
  · -- step
    intro n ih
    rw [add_succ, add_succ]
    have h := congrArg succ ih
    exact h

-- ## Associativity and commutativity

/-- **Theorem 5.** Addition is associative. -/
theorem add_assoc {N : Type u} [NaturalNumberAddition N] (a b c : N) :
    a + b + c = a + (b + c) := by
  refine zero_induction (fun c => a + b + c = a + (b + c)) ?_ ?_ c
  · -- zero
    rw [IsAddZero.add_zero, IsAddZero.add_zero]
  · -- step
    intro n ih
    rw [add_succ]
    rw [add_succ]
    rw [add_succ]
    rw [ih]


/-- Addition is associative, as a law. -/
instance {N : Type u} [NaturalNumberAddition N] : IsAddAssoc N :=
  ⟨add_assoc⟩

/-- **Theorem 6.** Addition is commutative. -/
theorem add_comm {N : Type u} [NaturalNumberAddition N] (a b : N) :
    a + b = b + a := by
  refine zero_induction (fun b => a + b = b + a) ?_ ?_ b
  · -- zero
    rw [IsAddZero.add_zero]
    rw [zero_add]
  · -- step
    intro n ih
    rw [add_succ]
    rw [succ_add]
    rw [ih]

/-- Addition is commutative, as a law. -/
instance {N : Type u} [NaturalNumberAddition N] : IsAddComm N :=
  ⟨add_comm⟩

-- ## Cancellation

/-- **Theorem 8.** A summand on the left can be cancelled. Landau states
it with `≠`: if `b ≠ c` then `a + b ≠ a + c`. -/
theorem add_left_cancel {N : Type u} [NaturalNumberAddition N] (a b c : N) :
    a + b = a + c → b = c := by
  refine zero_induction (fun a => a + b = a + c → b = c) ?_ ?_ a
  · -- zero
    intro h
    rw [zero_add, zero_add] at h
    exact h
  · -- step
    intro n ih h
    rw [succ_add, succ_add] at h
    have hpred := PeanoSystem.succ_injective h
    exact ih hpred

/-- A summand on the left can be cancelled, as a law. -/
instance {N : Type u} [NaturalNumberAddition N] : IsAddLeftCancel N :=
  ⟨add_left_cancel⟩

/-- A summand on the right can be cancelled. -/
theorem add_right_cancel {N : Type u} [NaturalNumberAddition N] (a b c : N) :
    b + a = c + a → b = c := by
  intro h
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel a b c h

/-- A summand on the right can be cancelled, as a law. -/
instance {N : Type u} [NaturalNumberAddition N] : IsAddRightCancel N :=
  ⟨add_right_cancel⟩

end NaturalNumbers
end Aim
