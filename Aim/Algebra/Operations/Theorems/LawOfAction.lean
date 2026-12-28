/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.LawOfAction
import Aim.Algebra.Operations.Interface.OppositeLaw
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about actions and laws of action

Bourbaki, *Algebra I*, I, §3, no. 1, pp. 24–25. For each mapping `g` of
`Ω × E` into `E` there is one and only one action whose law of left action is
`g`. The two round trips below state existence and uniqueness.
-/

namespace Aim

universe u v

namespace Action

/-- The action formed from `g` has `g` as its law of left action. -/
theorem lawOfLeftAction_ofLawOfLeftAction {Ω : Type u} {X : Type v} [SetModel X]
    [SetModel (Ω × X)] [SetModel ((Ω × X) × X)]
    (g : Mapping (Set.univ : Set (Ω × X)) (Set.univ : Set X)) :
    (ofLawOfLeftAction g).lawOfLeftAction = g := by
    sorry

/-- An action is recovered from its law of left action. -/
theorem ofLawOfLeftAction_lawOfLeftAction {Ω : Type u} {X : Type v} [SetModel X]
    [SetModel (Ω × X)] [SetModel ((Ω × X) × X)] (f : Action Ω X) :
    ofLawOfLeftAction f.lawOfLeftAction = f := by
    sorry

/-- The action formed from `g` has `g` as its law of right action. -/
theorem lawOfRightAction_ofLawOfRightAction {Ω : Type u} {X : Type v} [SetModel X]
    [SetModel (X × Ω)] [SetModel ((X × Ω) × X)]
    (g : Mapping (Set.univ : Set (X × Ω)) (Set.univ : Set X)) :
    (ofLawOfRightAction g).lawOfRightAction = g := by
    sorry

/-- An action is recovered from its law of right action. -/
theorem ofLawOfRightAction_lawOfRightAction {Ω : Type u} {X : Type v} [SetModel X]
    [SetModel (X × Ω)] [SetModel ((X × Ω) × X)] (f : Action Ω X) :
    ofLawOfRightAction f.lawOfRightAction = f := by
    sorry

end Action

namespace BinaryOperation

-- ## The actions derived from a law (Example 7, p. 25)

/-- The left action derived from a law has that law as its law of left
action. -/
theorem lawOfLeftAction_leftAction {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.leftAction.lawOfLeftAction = op.toMapping := by
    sorry

/-- The left action derived from a law has the opposite law as its law of
right action. -/
theorem lawOfRightAction_leftAction {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.leftAction.lawOfRightAction = op.opposite.toMapping := by
    sorry

/-- The right action derived from a law has that law as its law of right
action. -/
theorem lawOfRightAction_rightAction {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.rightAction.lawOfRightAction = op.toMapping := by
    sorry

/-- The right action derived from a law has the opposite law as its law of
left action. -/
theorem lawOfLeftAction_rightAction {X : Type u} [SetModel X] [SetModel (X × X)]
    [SetModel ((X × X) × X)] (op : BinaryOperation X) :
    op.rightAction.lawOfLeftAction = op.opposite.toMapping := by
    sorry

/-- When the law is commutative, the two derived actions coincide. -/
theorem Commutative.leftAction_eq_rightAction {X : Type u} {op : BinaryOperation X}
    (op_commutative : op.Commutative) : op.leftAction = op.rightAction := by
    sorry

end BinaryOperation

end Aim
