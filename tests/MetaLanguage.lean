import Aim.MetaLanguage.Nat

/-! Checks for the text algorithms and for `MetaNat`: that each operation
computes what its description says on small examples, and that a numeral
is its text of strokes. These check definitions, not learner theorem
exercises. -/

open Aim

-- ## Text algorithms, on texts of Lean's own characters

-- Cutting a text off the front leaves the rest.
example : MetaList.cutPrefix? ['a', 'b', 'c', 'd'] ['a', 'b'] = some ['c', 'd'] := by
  decide

-- The cut fails when the text does not begin that way.
example : MetaList.cutPrefix? ['a', 'b', 'c', 'd'] ['b'] = none := by
  decide

-- The cut fails when the text is too short.
example : MetaList.cutPrefix? ['a'] ['a', 'b'] = none := by
  decide

-- Each `a` is replaced and every other symbol is kept.
example : MetaList.substitute ['a', 'b', 'a'] 'a' ['x', 'y'] = ['x', 'y', 'b', 'x', 'y'] := by
  decide

-- Substituting the empty text deletes the symbol.
example : MetaList.substitute ['a', 'b', 'a'] 'a' [] = ['b'] := by
  decide

-- ## A numeral is its text of strokes

example : (0 : MetaNat) = [] := by
  rfl

example : (3 : MetaNat) = [Stroke.stroke, Stroke.stroke, Stroke.stroke] := by
  rfl

-- A `MetaNat` is a list, so list operations apply to it.
example (m n : MetaNat) : m + n = m ++ n := by
  rfl

-- ## The arithmetic computes

example : MetaNat.succ 2 = 3 := by
  decide

example : (2 : MetaNat) + 3 = 5 := by
  decide

example : (2 : MetaNat) * 3 = 6 := by
  decide

example : (3 : MetaNat) * 0 = 0 := by
  decide

example : (5 : MetaNat).sub? 2 = some 3 := by
  decide

example : (2 : MetaNat).sub? 5 = none := by
  decide

example : (2 : MetaNat) ≤ 5 := by
  decide

example : ¬(5 : MetaNat) ≤ 2 := by
  decide

-- ## To and from Lean's `Nat`

example : MetaNat.toNat 4 = 4 := by
  decide

example : MetaNat.ofNat 4 = 4 := by
  rfl
