/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.OppositeLaw
import Aim.Algebra.Operations.Interface.Properties
import Aim.Relations.Functions.Theorems.Involutive

/-!
# Theorems about the opposite law

Bourbaki, *Algebra I*, I, §1: Definition 2, p. 2, no. 3, p. 4, and no. 5, p. 7.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The opposite operation exchanges the two inputs. -/
theorem opposite_apply {X : Type u} (op : BinaryOperation X) (a b : X) :
    op.opposite a b = op b a := by
    sorry

/-- The opposite of the opposite law is the law. -/
theorem opposite_opposite {X : Type u} (op : BinaryOperation X) :
    op.opposite.opposite = op := by
    sorry

/-- Reversing the inputs is an involution on binary operations. -/
theorem opposite_involutive {X : Type u} :
    Involutive (opposite : BinaryOperation X → BinaryOperation X) := by
    sorry

/-- Two laws agree exactly when their opposites agree. -/
theorem opposite_eq_opposite_iff {X : Type u} {op₁ op₂ : BinaryOperation X} :
    op₁.opposite = op₂.opposite ↔ op₁ = op₂ := by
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

variable {X : Type u} {op : BinaryOperation X}

/-- A right identity becomes a left identity on reversing the inputs. -/
theorem isLeftIdentity_opposite_iff {e : X} :
    op.opposite.IsLeftIdentity e ↔ op.IsRightIdentity e := by
    sorry

theorem isIdentity_opposite_iff {e : X} :
    op.opposite.IsIdentity e ↔ op.IsIdentity e := by
    sorry

theorem isLeftAbsorbing_opposite_iff {z : X} :
    op.opposite.IsLeftAbsorbing z ↔ op.IsRightAbsorbing z := by
    sorry

theorem isRightAbsorbing_opposite_iff {z : X} :
    op.opposite.IsRightAbsorbing z ↔ op.IsLeftAbsorbing z := by
    sorry

theorem isAbsorbing_opposite_iff {z : X} :
    op.opposite.IsAbsorbing z ↔ op.IsAbsorbing z := by
    sorry

end BinaryOperation

end Aim
