/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.OppositeLaw
import Aim.Algebra.Operations.Interface.Translation
import Aim.Algebra.Operations.Interface.Properties
import Aim.Relations.Functions.Interface.Function

/-!
# Theorems about translations

Bourbaki, *Algebra I*, I, §2, no. 2, pp. 14–15. In Proposition 1 the order
of composition stays for left translations and reverses for right ones.
-/

namespace Aim

universe u

namespace BinaryOperation

-- ## Passing to the opposite law

/-- Left translations of the opposite law are right translations (p. 14). -/
theorem leftTranslation_opposite {X : Type u} (op : BinaryOperation X) (a : X) :
    op.opposite.leftTranslation a = op.rightTranslation a := by
    sorry

/-- Right translations of the opposite law are left translations (p. 14). -/
theorem rightTranslation_opposite {X : Type u} (op : BinaryOperation X) (a : X) :
    op.opposite.rightTranslation a = op.leftTranslation a := by
    sorry

-- ## Associativity

/-- Under an associative law, left translation by `op a b` is left
translation by `b` followed by left translation by `a` (Proposition 1). -/
theorem Associative.leftTranslation_op {X : Type u} {op : BinaryOperation X}
    (op_associative : op.Associative) (a b : X) :
    op.leftTranslation (op a b) = op.leftTranslation a ∘ op.leftTranslation b := by
    sorry

/-- Under an associative law, right translation by `op a b` is right
translation by `a` followed by right translation by `b` (Proposition 1). -/
theorem Associative.rightTranslation_op {X : Type u} {op : BinaryOperation X}
    (op_associative : op.Associative) (a b : X) :
    op.rightTranslation (op a b) = op.rightTranslation b ∘ op.rightTranslation a := by
    sorry

/-- The formula for left translations characterises associativity. Bourbaki
states one direction, as Proposition 1. -/
theorem associative_iff_leftTranslation_op {X : Type u} {op : BinaryOperation X} :
    op.Associative ↔
        ∀ a b, op.leftTranslation (op a b) = op.leftTranslation a ∘ op.leftTranslation b := by
    sorry

-- ## Identity and subsets

/-- `e` is a left identity exactly when left translation by `e` is the
identity mapping. -/
theorem isLeftIdentity_iff_leftTranslation_eq {X : Type u} {op : BinaryOperation X} {e : X} :
    op.IsLeftIdentity e ↔ op.leftTranslation e = fun x => x := by
    sorry

/-- `e` is a right identity exactly when right translation by `e` is the
identity mapping. -/
theorem isRightIdentity_iff_rightTranslation_eq {X : Type u} {op : BinaryOperation X} {e : X} :
    op.IsRightIdentity e ↔ op.rightTranslation e = fun x => x := by
    sorry

/-- Composing `{a}` with `B` gives the image of `B` under left translation
by `a`. Bourbaki writes `a ⊤ B` for it (§1, no. 1, p. 2). -/
theorem onSubsets_singleton_left {X : Type u} [SetModel X] [SetModel (X × X)]
    (op : BinaryOperation X) (a : X) (B : Set X) :
    op.onSubsets {a} B = image (op.leftTranslation a) B := by
    sorry

/-- Composing `A` with `{b}` gives the image of `A` under right translation
by `b`. -/
theorem onSubsets_singleton_right {X : Type u} [SetModel X] [SetModel (X × X)]
    (op : BinaryOperation X) (A : Set X) (b : X) :
    op.onSubsets A {b} = image (op.rightTranslation b) A := by
    sorry

end BinaryOperation

end Aim
