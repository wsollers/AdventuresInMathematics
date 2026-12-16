import Aim.Algebra.Theorems.OrderedField.Subtraction.Rules

/-! # `#laws`: the laws a proof rests on -/

open Aim

-- One law, cited directly.
theorem lawsDirect {X : Type} [Add X] [IsAddComm X] (a b : X) : a + b = b + a := by
  exact IsAddComm.add_comm a b

/--
info: lawsDirect rests on 1 laws:
  IsAddComm.add_comm
No open proof under it.
-/
#guard_msgs in
#laws lawsDirect

-- No law: the same thing on both sides of an equation is congruence.
theorem lawsNone {X : Type} [Add X] (a b c : X) (h : a = b) : a + c = b + c := by
  add_both_sides c at h
  exact h

/--
info: lawsNone rests on 0 laws:
No open proof under it.
-/
#guard_msgs in
#laws lawsNone

-- A move names its laws: the order law, and the laws the tidy used.
theorem lawsMove {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (a b : X)
    (h : 0 ≤ a - b) : b ≤ a := by
  add_both_sides b at h
  exact h

/--
info: lawsMove rests on 8 laws:
  IsAddAssoc.add_assoc
  IsAddComm.add_comm
  IsAddNegCancel.add_neg_cancel
  IsAddZero.add_zero
  IsNegAddCancel.neg_add_cancel
  IsOrderedAddMonoid.add_le_add_left
  IsSubEqAddNeg.sub_eq_add_neg
  IsZeroAdd.zero_add
No open proof under it.
-/
#guard_msgs in
#laws lawsMove

-- An open proof is reported, also when it lies under another lemma.
theorem lawsOpen {X : Type} [Add X] [IsAddComm X] (a b : X) : a + b = b + a := by
  sorry

theorem lawsOverOpen {X : Type} [Add X] [IsAddComm X] (a b c : X) :
    a + b + c = c + (b + a) := by
  rw [lawsOpen a b, IsAddComm.add_comm]

/--
info: lawsOverOpen rests on 1 laws:
  IsAddComm.add_comm
Open proofs under it: lawsOpen
-/
#guard_msgs in
#laws lawsOverOpen
