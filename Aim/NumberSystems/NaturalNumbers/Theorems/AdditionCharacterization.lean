import Aim.PeanoSystem.Interface.PeanoSystem

/-!
# Existence and uniqueness of natural-number addition

Fix a Peano system. The two recursion equations determine a binary operation
on its carrier (Landau, *Foundations of Analysis*, Chapter I, Theorem 4,
adapted to base zero). A construction supplies an operation with these
equations in its `NaturalNumberAddition` certificate.
-/

namespace Aim.NaturalNumbers

universe u

/-- The base and successor equations for a candidate natural-number sum. -/
def IsAddition {N : Type u} [PeanoSystem N] (op : N → N → N) : Prop :=
    (∀ a : N, op a PeanoSystem.base = a) ∧
        (∀ a b : N, op a (succ b) = succ (op a b))

/-- Every Peano system admits an operation satisfying the addition equations. -/
theorem exists_addition {N : Type u} [PeanoSystem N] :
    ∃ op : N → N → N, IsAddition op := by
    sorry

/-- The addition equations determine the whole binary operation on a fixed
Peano system. -/
theorem addition_unique {N : Type u} [PeanoSystem N] {op other : N → N → N}
    (op_is_addition : IsAddition op) (other_is_addition : IsAddition other) :
    op = other := by
    sorry

end Aim.NaturalNumbers
