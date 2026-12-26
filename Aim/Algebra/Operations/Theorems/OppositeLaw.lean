/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.OppositeLaw
import Aim.Algebra.Laws.Operation

/-!
# Theorems about the opposite law

Bourbaki, *Algebra I*, I, §1: Definition 2, p. 2, no. 3, p. 4, and no. 5, p. 7.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The opposite of the opposite law is the law. -/
theorem opposite_opposite {X : Type u} (op : BinaryOperation X) :
    op.opposite.opposite = op := by
    sorry

/-- The opposite law of an associative law is associative (p. 4). -/
theorem Associative.opposite {X : Type u} {op : BinaryOperation X}
    (op_associative : op.Associative) : op.opposite.Associative := by
    sorry

/-- A law is commutative exactly when it equals its opposite. Bourbaki
states the forward direction (p. 7). -/
theorem commutative_iff_opposite_eq {X : Type u} {op : BinaryOperation X} :
    op.Commutative ↔ op.opposite = op := by
    sorry

/-- A left identity of a law is a right identity of the opposite law. -/
theorem isRightIdentity_opposite_iff {X : Type u} {op : BinaryOperation X} {e : X} :
    op.opposite.IsRightIdentity e ↔ op.IsLeftIdentity e := by
    sorry

end BinaryOperation

end Aim
