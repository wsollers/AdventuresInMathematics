import Aim.OrderTheory.Chains

/-! Check the comparability notation and the chain definitions on a
two-element order in which the two elements are incomparable. -/

namespace ChainsTests

open Aim

inductive Two where
  | left
  | right

-- Equality as the order: different elements are incomparable.
instance : LE Two where
  le := Eq

-- `∥` binds as `≤` does, so `¬` and `∧` apply to the whole comparison.
example (a b : Two) : (a ∥ b) = Incomparable a b := by
  rfl

example (a b : Two) : (¬ a ∥ b ∧ a ≤ b) = ((¬ Incomparable a b) ∧ a ≤ b) := by
  rfl

/-- info: Two.left ∥ Two.right : Prop -/
#guard_msgs in
#check Two.left ∥ Two.right

example : Two.left ∥ Two.right := by
  constructor
  · intro h
    cases h
  · intro h
    cases h

example : ¬ Comparable Two.left Two.right := by
  intro h
  cases h with
  | inl h => cases h
  | inr h => cases h

-- The whole type is an antichain and not a chain.
example : IsAntichain (Set.univ : Set Two) := by
  intro a _ b _ hab
  exact hab

example : ¬ IsChain (Set.univ : Set Two) := by
  intro h
  cases h Two.left Set.mem_univ Two.right Set.mem_univ with
  | inl h => cases h
  | inr h => cases h

-- Both elements are maximal; neither is greatest.
example : IsMaximal (Set.univ : Set Two) Two.left := by
  constructor
  · exact Set.mem_univ
  · intro x _ hx
    exact hx

example : ¬ IsGreatest (Set.univ : Set Two) Two.left := by
  intro h
  cases h.2 Two.right Set.mem_univ

end ChainsTests
