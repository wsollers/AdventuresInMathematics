import Aim.Algebra.Theorems.Divisibility
import Aim.Algebra.Arithmetic.Division.Field
import Aim.NumberSystems.NaturalNumbers.Theorems.Division
import Aim.NumberSystems.NaturalNumbers.Theorems.GCD
import Aim.Sequences.FiniteSequences
import Aim.Sequences.Progressions
import Aim.NumberSystems.NaturalNumbers.Constructions.LeanNat.Satisfies.NaturalNumbers

/-! Checks for divisibility, the primes, division with a remainder, the
greatest common divisor, and the sums of the first terms of a sequence:
that each can be written for any system of natural numbers, that `∣` holds
on a field and on the natural numbers through the same laws, and what the
definitions say on the default model. These check definitions and
instances, not learner theorem exercises: the theorems cited here may
still be open. -/

open scoped Aim
open Aim (succ Sequence FiniteSequence Even Odd IsDivisor IsFactor IsMultiple)
open Aim.NaturalNumbers
  (Prime Composite Coprime RelativelyPrime InLowestTerms IsQuotientRemainder
    IsQuotient IsRemainder IsGCD IsLCM)

universe u

/-- `a < b` on the default model, from the two decisions of `≤`. The order
`<` has no decision procedure of its own; `≤` has. -/
theorem lt_of_decide {a b : Aim.LeanNat} (h1 : a ≤ b) (h2 : ¬b ≤ a) :
    a < b := by
  exact (Aim.NaturalNumbers.lt_iff_le_not_le a b).mpr ⟨h1, h2⟩

-- ## `∣` can be written, and means `b = a * c`

example {N : Type u} [Aim.NaturalNumbers N] (m k : N) : Prop :=
  m ∣ k

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) : m ∣ m * n := by
  exact Aim.dvd_def.mpr ⟨n, rfl⟩

-- Divisor, factor and multiple are `∣`: the same proof proves each.
example {N : Type u} [Aim.NaturalNumbers N] (m n : N) :
    IsDivisor m (m * n) := by
  exact Aim.dvd_def.mpr ⟨n, rfl⟩

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) :
    IsFactor m (m * n) := by
  exact Aim.dvd_def.mpr ⟨n, rfl⟩

example {N : Type u} [Aim.NaturalNumbers N] (m n : N) :
    IsMultiple (m * n) m := by
  exact Aim.dvd_def.mpr ⟨n, rfl⟩

-- ## The laws of `∣` reach the natural numbers and a field

-- The natural numbers are a commutative semiring, so the general laws
-- apply with nothing more said.
example {N : Type u} [Aim.NaturalNumbers N] (a b c : N)
    (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  exact Aim.dvd_trans hab hbc

example {N : Type u} [Aim.NaturalNumbers N] (a b c : N)
    (hb : a ∣ b) (hc : a ∣ c) : a ∣ b + c := by
  exact Aim.dvd_add hb hc

example {N : Type u} [Aim.NaturalNumbers N] (a : N) : a ∣ 0 := by
  exact Aim.dvd_zero a

example {F : Type u} [Aim.Field F] (a b : F) : a ∣ a * b := by
  exact Aim.dvd_mul_right a b

example {F : Type u} [Aim.Field F] (a : F) : a ∣ a := by
  exact Aim.dvd_refl a

-- On Lean's own `Nat` the symbol keeps Lean's meaning and is decided.
example : (3 : Nat) ∣ 12 := by
  decide

-- On the default model the definition is the project's.
example : (3 : Aim.LeanNat) ∣ 12 := by
  exact Aim.dvd_def.mpr ⟨4, rfl⟩

-- ## Even and odd

example {N : Type u} [Aim.NaturalNumbers N] (n : N) : Even (n + n) := by
  exact ⟨n, rfl⟩

example {N : Type u} [Aim.NaturalNumbers N] (n : N) : Odd (2 * n + 1) := by
  exact ⟨n, rfl⟩

example : Even (6 : Aim.LeanNat) := by
  exact ⟨3, rfl⟩

example : Odd (7 : Aim.LeanNat) := by
  exact ⟨3, rfl⟩

example {N : Type u} [Aim.NaturalNumbers N] (n : N) : Even n ∨ Odd n := by
  exact Aim.NaturalNumbers.even_or_odd n

-- ## Composite and prime

example : Composite (6 : Aim.LeanNat) := by
  exact ⟨2, 3, lt_of_decide (by decide) (by decide),
    lt_of_decide (by decide) (by decide), rfl⟩

example {N : Type u} [Aim.NaturalNumbers N] (p : N) (h : Prime p) :
    1 < p := by
  exact h.one_lt

example {N : Type u} [Aim.NaturalNumbers N] (n : N) (h : 1 < n) :
    ∃ p : N, Prime p ∧ p ∣ n := by
  exact Aim.NaturalNumbers.exists_prime_and_dvd h

-- ## Relatively prime and lowest terms are one statement

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) (h : Coprime a b) :
    RelativelyPrime a b := by
  exact h

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) (h : Coprime a b) :
    InLowestTerms a b := by
  exact h

-- ## Quotient and remainder

-- `17` divided by `5` is `3`, remainder `2`.
example : IsQuotientRemainder (17 : Aim.LeanNat) 5 3 2 := by
  exact ⟨rfl, lt_of_decide (by decide) (by decide)⟩

example : IsQuotient (17 : Aim.LeanNat) 5 3 := by
  exact ⟨2, rfl, lt_of_decide (by decide) (by decide)⟩

example : IsRemainder (17 : Aim.LeanNat) 5 2 := by
  exact ⟨3, rfl, lt_of_decide (by decide) (by decide)⟩

example {N : Type u} [Aim.NaturalNumbers N] (b a q₁ r₁ q₂ r₂ : N)
    (h₁ : IsQuotientRemainder b a q₁ r₁)
    (h₂ : IsQuotientRemainder b a q₂ r₂) : r₁ = r₂ := by
  exact (h₁.unique h₂).2

-- ## The greatest common divisor and the least common multiple

example {N : Type u} [Aim.NaturalNumbers N] (a b d e : N)
    (hd : IsGCD a b d) (he : IsLCM a b e) : d * e = a * b := by
  exact Aim.NaturalNumbers.mul_eq_mul_of_isGCD_of_isLCM hd he

example {N : Type u} [Aim.NaturalNumbers N] (a b d : N) (h : IsGCD a b d) :
    d ∣ a := by
  exact h.1.1

-- ## Sequences: finite sequences and the first terms

example {N : Type u} [Aim.NaturalNumbers N] (a : Sequence N (Aim.Set.univ : Aim.Set N)) (m k : N)
    (h : k < m) : ((a.firstTerms m).toSubtype ⟨k, Aim.Set.mem_setOf_iff.mpr h⟩).val = a k := by
  rfl

example {N : Type u} [Aim.NaturalNumbers N] (m : N)
    (b : FiniteSequence N m (Aim.Set.univ : Aim.Set N)) (k : N) (h : k < m) : N :=
  (b.toSubtype ⟨k, Aim.Set.mem_setOf_iff.mpr h⟩).val

-- The sum of the first term alone is `0 + a 0`, by the two equations.
example {N : Type u} [Aim.NaturalNumbers N] (a : Sequence N (Aim.Set.univ : Aim.Set N)) :
    a.partialSum (succ 0) = 0 + a 0 := by
  rw [Aim.Sequence.partialSum_succ, Aim.Sequence.partialSum_zero]

example {N : Type u} [Aim.NaturalNumbers N] (a : Sequence N (Aim.Set.univ : Aim.Set N)) :
    a.partialProd (succ 0) = 1 * a 0 := by
  rw [Aim.Sequence.partialProd_succ, Aim.Sequence.partialProd_zero]

-- The sum is written for a sequence in any type with `0` and `+`.
example {N : Type u} [Aim.NaturalNumbers N] {F : Type u} [Aim.Field F]
    (a : Sequence N (Aim.Set.univ : Aim.Set F)) (n : N) :
    a.partialSum (succ n) = a.partialSum n + a n := by
  exact Aim.Sequence.partialSum_succ a n

-- ## Arithmetic and geometric sequences

-- The sequence `c, c + d, c + 2d, …` is arithmetic.
example {N : Type u} [Aim.NaturalNumbers N] (c d : N) :
    Sequence.IsArithmetic (Aim.Function.ofLean fun n : N => c + n * d) := by
  exact ⟨c, d, fun _ => rfl⟩

-- The sequence `c, c r, c r², …` is geometric.
example {N : Type u} [Aim.NaturalNumbers N] (c r : N) :
    Sequence.IsGeometric (Aim.Function.ofLean fun n : N => c * r ^ n) := by
  exact ⟨c, r, fun _ => rfl⟩

-- ## What the two equations of the sum depend on

-- `partialSum` is built with `recurse`, which is chosen from the recursion
-- theorem of `Aim/PeanoSystem/Theorems/Recursion.lean`. That theorem's
-- proof is open, so the equations depend on it.
/--
info: 'Aim.Sequence.partialSum_succ' depends on axioms: [sorryAx, Classical.choice]
-/
#guard_msgs in
#print axioms Aim.Sequence.partialSum_succ
