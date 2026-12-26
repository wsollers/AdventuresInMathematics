import Aim.Algebra.Elements.ElementsAggregator
import Aim.Algebra.Structures.MonoidData

/-! Checks for the special elements of `Aim/Algebra/Elements`, on the natural
numbers with addition and with multiplication. These check definitions, not
learner theorem exercises. -/

open Aim

-- ## Addition: 0 is the identity, and the only invertible element

/-- 0 is the identity of addition. -/
example : (addition Nat).IsIdentity 0 := by
  exact ⟨Nat.zero_add, Nat.add_zero⟩

/-- Every natural number is cancellable under addition. -/
example (a : Nat) : (addition Nat).IsCancellable a := by
  exact ⟨fun _ _ sum_eq => Nat.add_left_cancel sum_eq,
    fun _ _ sum_eq => Nat.add_right_cancel sum_eq⟩

/-- 1 has no inverse under addition. -/
example : ¬ (addition Nat).IsInvertible 0 1 := by
  intro one_invertible
  obtain ⟨b, sum_eq, _⟩ := one_invertible
  exact Nat.succ_ne_zero b sum_eq

/-- Addition has no absorbing element. -/
example (z : Nat) : ¬ (addition Nat).IsAbsorbing z := by
  intro z_absorbing
  exact Nat.succ_ne_self z (z_absorbing.1 1)

-- ## Multiplication: 1 is the identity and 0 is absorbing

/-- 1 is the identity of multiplication. -/
example : (multiplication Nat).IsIdentity 1 := by
  exact ⟨Nat.one_mul, Nat.mul_one⟩

/-- 0 is the absorbing element of multiplication. -/
example : (multiplication Nat).IsAbsorbing 0 := by
  exact ⟨Nat.zero_mul, Nat.mul_zero⟩

/-- 0 and 1 are idempotent under multiplication. -/
example : (multiplication Nat).IsIdempotent 0 ∧ (multiplication Nat).IsIdempotent 1 := by
  exact ⟨rfl, rfl⟩

/-- 2 is not idempotent under multiplication. -/
example : ¬ (multiplication Nat).IsIdempotent 2 := by
  intro two_idempotent
  exact absurd (show 2 * 2 = 2 from two_idempotent) (by decide)

/-- 0 is not cancellable under multiplication: 0 * 1 = 0 * 2. -/
example : ¬ (multiplication Nat).IsLeftCancellable 0 := by
  intro zero_cancellable
  exact absurd (zero_cancellable 1 2 rfl) (by decide)

-- ## The distinguished element is data, and its property a certificate

example : (MonoidData.ofTuple ⟨Nat, 0, (· + ·)⟩).op.IsIdentity
    (MonoidData.ofTuple ⟨Nat, 0, (· + ·)⟩).distinguishedElement := by
  exact ⟨Nat.zero_add, Nat.add_zero⟩

example : (MonoidData.ofTuple ⟨Nat, 1, (· * ·)⟩).op.IsIdentity
    (MonoidData.ofTuple ⟨Nat, 1, (· * ·)⟩).distinguishedElement := by
  exact ⟨Nat.one_mul, Nat.mul_one⟩
