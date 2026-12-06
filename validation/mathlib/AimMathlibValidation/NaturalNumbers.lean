import Aim.NumberSystems.NaturalNumbers.NaturalNumbersAggregator
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.Nat

/-!
# Natural Number Validation

This file checks the project's natural numbers against the `ℕ` of Lean and
Mathlib. It has four parts.

1. **The conversion.** `Aim.LeanNat` is Lean's `Nat` under another name.
   `toMathlib` and `fromMathlib` pass between the two, and each undoes the
   other.
2. **The conversion respects the structure.** `0`, `1`, the successor, `+`,
   `*`, `≤` and `<` of the project's contract `Aim.NaturalNumbers`, read on
   `Aim.LeanNat`, are the ones Mathlib uses on `ℕ`.
3. **The project's theorems, on Mathlib's `ℕ`.** Each theorem proved from
   the contract is stated again in the namespace `FromContract`, about `ℕ`
   and in Mathlib's notation, and is proved from the project's theorem and
   part 2 only.
4. **The same statements.** Each theorem of part 3 is compared with the
   theorem of the same content in Lean's core library and in Mathlib.

How a theorem is carried in part 3:

* an equation between elements of `ℕ` is reduced to an equation between
  elements of `Aim.LeanNat` by `fromMathlib_injective`;
* the conversion is moved inside `+`, `*` and the successor by the lemmas
  of part 2;
* a hypothesis `m ≤ n` is taken to `Aim.LeanNat`, and a conclusion is
  brought back, by `fromMathlib_le`;
* what remains is the project's theorem.

No proof in part 3 uses a theorem about `ℕ` from Lean's core library or
from Mathlib. A proof `by rfl` in part 4 succeeds only when the two
theorems have the same statement.

Everything here is proved. This package is the one place where Mathlib is
imported, and nothing in `Aim/` imports it.

Throughout, `a` and `b` are elements of `Aim.LeanNat`, and `m`, `n` and `k`
are elements of `ℕ`.
-/

namespace AimMathlibValidation.NaturalNumbers

-- ## 1. The conversion

/-- Regard the Aim Lean-natural construction as Lean/Mathlib's `ℕ`. -/
def toMathlib (a : Aim.LeanNat) : ℕ :=
  a

/-- Regard Lean/Mathlib's `ℕ` as the Aim Lean-natural construction. -/
def fromMathlib (n : ℕ) : Aim.LeanNat :=
  n

theorem fromMathlib_toMathlib (a : Aim.LeanNat) :
    fromMathlib (toMathlib a) = a := by
  rfl

theorem toMathlib_fromMathlib (n : ℕ) :
    toMathlib (fromMathlib n) = n := by
  rfl

/-- Two elements of `Aim.LeanNat` with the same image in `ℕ` are equal. -/
theorem toMathlib_injective (a b : Aim.LeanNat) :
    toMathlib a = toMathlib b → a = b := by
  intro h
  have h' := congrArg fromMathlib h
  rw [fromMathlib_toMathlib, fromMathlib_toMathlib] at h'
  exact h'

/-- Two elements of `ℕ` with the same image in `Aim.LeanNat` are equal. -/
theorem fromMathlib_injective (m n : ℕ) :
    fromMathlib m = fromMathlib n → m = n := by
  intro h
  have h' := congrArg toMathlib h
  rw [toMathlib_fromMathlib, toMathlib_fromMathlib] at h'
  exact h'

-- ## 2. The conversion respects the structure

-- ### From `Aim.LeanNat` to `ℕ`

theorem toMathlib_zero :
    toMathlib (0 : Aim.LeanNat) = 0 := by
  rfl

theorem toMathlib_one :
    toMathlib (1 : Aim.LeanNat) = 1 := by
  rfl

theorem toMathlib_succ (a : Aim.LeanNat) :
    toMathlib (Aim.succ a) = toMathlib a + 1 := by
  rfl

theorem toMathlib_add (a b : Aim.LeanNat) :
    toMathlib (a + b) = toMathlib a + toMathlib b := by
  rfl

theorem toMathlib_mul (a b : Aim.LeanNat) :
    toMathlib (a * b) = toMathlib a * toMathlib b := by
  rfl

theorem toMathlib_le (a b : Aim.LeanNat) :
    toMathlib a ≤ toMathlib b ↔ a ≤ b := by
  exact Iff.rfl

theorem toMathlib_lt (a b : Aim.LeanNat) :
    toMathlib a < toMathlib b ↔ a < b := by
  exact Iff.rfl

-- ### From `ℕ` to `Aim.LeanNat`

theorem fromMathlib_zero :
    fromMathlib 0 = (0 : Aim.LeanNat) := by
  rfl

theorem fromMathlib_one :
    fromMathlib 1 = (1 : Aim.LeanNat) := by
  rfl

theorem fromMathlib_succ (n : ℕ) :
    fromMathlib (n + 1) = Aim.succ (fromMathlib n) := by
  rfl

theorem fromMathlib_add (m n : ℕ) :
    fromMathlib (m + n) = fromMathlib m + fromMathlib n := by
  rfl

theorem fromMathlib_mul (m n : ℕ) :
    fromMathlib (m * n) = fromMathlib m * fromMathlib n := by
  rfl

theorem fromMathlib_le (m n : ℕ) :
    fromMathlib m ≤ fromMathlib n ↔ m ≤ n := by
  exact Iff.rfl

theorem fromMathlib_lt (m n : ℕ) :
    fromMathlib m < fromMathlib n ↔ m < n := by
  exact Iff.rfl

-- ### Numerals
--
-- A numeral in `Aim.LeanNat` is that many ones added together
-- (`Aim/Algebra/Numerals.lean`). It is the number Mathlib writes the same
-- way.

example : fromMathlib 4 = (4 : Aim.LeanNat) := by
  rfl

example : toMathlib (2 + 3 : Aim.LeanNat) = 5 := by
  rfl

-- ## 3. The project's theorems, on Mathlib's `ℕ`

namespace FromContract

-- ### Addition
--
-- `Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean`.

/-- `Aim.NaturalNumbers.zero_add` on `ℕ`. -/
theorem zero_add (n : ℕ) :
    0 + n = n := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_zero]
  exact Aim.NaturalNumbers.zero_add (fromMathlib n)

/-- `Aim.NaturalNumbers.succ_add` on `ℕ`. -/
theorem succ_add (m n : ℕ) :
    m + 1 + n = m + n + 1 := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_succ, fromMathlib_succ, fromMathlib_add]
  exact Aim.NaturalNumbers.succ_add (fromMathlib m) (fromMathlib n)

/-- `Aim.NaturalNumbers.add_assoc` (Landau, Theorem 5) on `ℕ`. -/
theorem add_assoc (m n k : ℕ) :
    m + n + k = m + (n + k) := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_add, fromMathlib_add, fromMathlib_add]
  exact Aim.NaturalNumbers.add_assoc (fromMathlib m) (fromMathlib n) (fromMathlib k)

/-- `Aim.NaturalNumbers.add_comm` (Landau, Theorem 6) on `ℕ`. -/
theorem add_comm (m n : ℕ) :
    m + n = n + m := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_add]
  exact Aim.NaturalNumbers.add_comm (fromMathlib m) (fromMathlib n)

/-- `Aim.NaturalNumbers.add_left_cancel` (Landau, Theorem 8) on `ℕ`. -/
theorem add_left_cancel (m n k : ℕ) :
    m + n = m + k → n = k := by
  intro h
  apply fromMathlib_injective
  have h' := congrArg fromMathlib h
  rw [fromMathlib_add, fromMathlib_add] at h'
  exact Aim.NaturalNumbers.add_left_cancel
    (fromMathlib m) (fromMathlib n) (fromMathlib k) h'

/-- `Aim.NaturalNumbers.add_right_cancel` on `ℕ`. -/
theorem add_right_cancel (n m k : ℕ) :
    n + m = k + m → n = k := by
  intro h
  apply fromMathlib_injective
  have h' := congrArg fromMathlib h
  rw [fromMathlib_add, fromMathlib_add] at h'
  exact Aim.NaturalNumbers.add_right_cancel
    (fromMathlib m) (fromMathlib n) (fromMathlib k) h'

-- ### The order
--
-- `Aim/NumberSystems/NaturalNumbers/Theorems/Ordering.lean`.

/-- `Aim.NaturalNumbers.le_refl` on `ℕ`. -/
theorem le_refl (n : ℕ) :
    n ≤ n := by
  have h := Aim.NaturalNumbers.le_refl (fromMathlib n)
  exact (fromMathlib_le n n).mp h

/-- `Aim.NaturalNumbers.le_trans` (Landau, Theorem 17) on `ℕ`. -/
theorem le_trans (m n k : ℕ) :
    m ≤ n → n ≤ k → m ≤ k := by
  intro hmn hnk
  have hmn' := (fromMathlib_le m n).mpr hmn
  have hnk' := (fromMathlib_le n k).mpr hnk
  have h := Aim.NaturalNumbers.le_trans
    (fromMathlib m) (fromMathlib n) (fromMathlib k) hmn' hnk'
  exact (fromMathlib_le m k).mp h

/-- `Aim.NaturalNumbers.le_antisymm` on `ℕ`. -/
theorem le_antisymm (m n : ℕ) :
    m ≤ n → n ≤ m → m = n := by
  intro hmn hnm
  apply fromMathlib_injective
  have hmn' := (fromMathlib_le m n).mpr hmn
  have hnm' := (fromMathlib_le n m).mpr hnm
  exact Aim.NaturalNumbers.le_antisymm (fromMathlib m) (fromMathlib n) hmn' hnm'

/-- `Aim.NaturalNumbers.le_total` on `ℕ`. -/
theorem le_total (m n : ℕ) :
    m ≤ n ∨ n ≤ m := by
  have h := Aim.NaturalNumbers.le_total (fromMathlib m) (fromMathlib n)
  rw [fromMathlib_le, fromMathlib_le] at h
  exact h

/-- `Aim.NaturalNumbers.add_le_add_right` (Landau, Theorem 19) on `ℕ`. -/
theorem add_le_add_right (m n : ℕ) :
    m ≤ n → ∀ k : ℕ, m + k ≤ n + k := by
  intro hmn k
  have hmn' := (fromMathlib_le m n).mpr hmn
  have h := Aim.NaturalNumbers.add_le_add_right
    (fromMathlib m) (fromMathlib n) hmn' (fromMathlib k)
  rw [← fromMathlib_add, ← fromMathlib_add, fromMathlib_le] at h
  exact h

-- ### The equations of the contract
--
-- The four equations that define `+` and `*` in `Aim.NaturalNumbers`. No
-- theorem about `*` is proved from the contract yet, so these two are what
-- can be carried for it.

/-- The contract's `a + 0 = a` on `ℕ`. -/
theorem add_zero (n : ℕ) :
    n + 0 = n := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_zero]
  exact Aim.IsAddZero.add_zero (fromMathlib n)

/-- The contract's `a + succ b = succ (a + b)` on `ℕ`. -/
theorem add_succ (m n : ℕ) :
    m + (n + 1) = m + n + 1 := by
  apply fromMathlib_injective
  rw [fromMathlib_add, fromMathlib_succ, fromMathlib_succ, fromMathlib_add]
  exact Aim.NaturalNumbers.add_succ (fromMathlib m) (fromMathlib n)

/-- The contract's `a * 0 = 0` on `ℕ`. -/
theorem mul_zero (n : ℕ) :
    n * 0 = 0 := by
  apply fromMathlib_injective
  rw [fromMathlib_mul, fromMathlib_zero]
  exact Aim.IsMulZero.mul_zero (fromMathlib n)

/-- The contract's `a * succ b = a * b + a` on `ℕ`. -/
theorem mul_succ (m n : ℕ) :
    m * (n + 1) = m * n + m := by
  apply fromMathlib_injective
  rw [fromMathlib_mul, fromMathlib_succ, fromMathlib_add, fromMathlib_mul]
  exact Aim.NaturalNumbers.mul_succ (fromMathlib m) (fromMathlib n)

end FromContract

-- ## 4. The same statements as Lean's core library and Mathlib
--
-- Each line is an equation between two proofs. Lean accepts it only when
-- the two theorems have the same statement, so each line checks that the
-- project's theorem, carried to `ℕ`, says what the other theorem says.

-- ### Lean's core library

example : @FromContract.zero_add = @Nat.zero_add := by rfl
example : @FromContract.succ_add = @Nat.succ_add := by rfl
example : @FromContract.add_assoc = @Nat.add_assoc := by rfl
example : @FromContract.add_comm = @Nat.add_comm := by rfl
example : @FromContract.add_left_cancel = @Nat.add_left_cancel := by rfl
example : @FromContract.add_right_cancel = @Nat.add_right_cancel := by rfl
example : @FromContract.le_refl = @Nat.le_refl := by rfl
example : @FromContract.le_trans = @Nat.le_trans := by rfl
example : @FromContract.le_antisymm = @Nat.le_antisymm := by rfl
example : @FromContract.le_total = @Nat.le_total := by rfl
example : @FromContract.add_le_add_right = @Nat.add_le_add_right := by rfl
example : @FromContract.add_zero = @Nat.add_zero := by rfl
example : @FromContract.add_succ = @Nat.add_succ := by rfl
example : @FromContract.mul_zero = @Nat.mul_zero := by rfl
example : @FromContract.mul_succ = @Nat.mul_succ := by rfl

-- ### Mathlib's theorems for any suitable structure, used at `ℕ`
--
-- These are stated in Mathlib for a monoid, an ordered structure and so
-- on. Each comparison also checks that the `+`, `*` and `≤` which Mathlib's
-- structures give to `ℕ` are the ones of the project's contract.

example (n : ℕ) :
    FromContract.zero_add n = zero_add n := by rfl
example (n : ℕ) :
    FromContract.add_zero n = add_zero n := by rfl
example (m n k : ℕ) :
    FromContract.add_assoc m n k = add_assoc m n k := by rfl
example (m n : ℕ) :
    FromContract.add_comm m n = add_comm m n := by rfl
example (m n k : ℕ) (h : m + n = m + k) :
    FromContract.add_left_cancel m n k h = add_left_cancel h := by rfl
example (n m k : ℕ) (h : n + m = k + m) :
    FromContract.add_right_cancel n m k h = add_right_cancel h := by rfl
example (n : ℕ) :
    FromContract.mul_zero n = MulZeroClass.mul_zero n := by rfl
example (n : ℕ) :
    FromContract.le_refl n = le_refl n := by rfl
example (m n k : ℕ) (h₁ : m ≤ n) (h₂ : n ≤ k) :
    FromContract.le_trans m n k h₁ h₂ = le_trans h₁ h₂ := by rfl
example (m n : ℕ) (h₁ : m ≤ n) (h₂ : n ≤ m) :
    FromContract.le_antisymm m n h₁ h₂ = le_antisymm h₁ h₂ := by rfl
example (m n : ℕ) :
    FromContract.le_total m n = le_total m n := by rfl

-- A difference in naming. The project's `add_le_add_right` adds the same
-- number on the right of both sides: from `m ≤ n` it gives `m + k ≤ n + k`.
-- Lean's core library uses the name the same way (`Nat.add_le_add_right`,
-- compared above). In Mathlib at this version that statement is called
-- `add_le_add_left`, and Mathlib's `add_le_add_right` is the statement
-- with the same number added on the left: from `m ≤ n` it gives
-- `k + m ≤ k + n`.

example (m n : ℕ) (h : m ≤ n) (k : ℕ) :
    FromContract.add_le_add_right m n h k = add_le_add_left h k := by rfl

end AimMathlibValidation.NaturalNumbers
