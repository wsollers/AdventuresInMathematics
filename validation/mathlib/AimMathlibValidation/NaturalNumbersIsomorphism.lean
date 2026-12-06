import AimMathlibValidation.NaturalNumbers

/-!
# Every system of natural numbers is Mathlib's `ℕ`, relabelled

`NaturalNumbers.lean` compares `ℕ` with one system, `Aim.LeanNat`. This
file compares `ℕ` with every system: any type `N` that satisfies the
project's contract `Aim.NaturalNumbers`.

1. **The map.** `fromNat N` sends `0` to `0` and `n + 1` to the successor
   of the image of `n`. It is defined by Lean's own recursion on `ℕ`.
2. **It respects the structure.** `0`, `1`, the successor, `+`, `*`, `≤`
   and `<`.
3. **It is a one-to-one correspondence.** Every element of `N` is the
   image of exactly one element of `ℕ`. It is the only map from `ℕ` to
   `N` that respects `0` and the successor.
4. **The inverse.** `toNat N` goes back, and respects the structure too.
   `exists_isomorphism` collects parts 1 to 4 in one statement.
5. **Theorems of `ℕ`, on any system.** The namespace `FromMathlib` carries
   theorems of Lean's core library to an arbitrary `N`.

With `NaturalNumbers.lean` this gives both directions. A theorem proved
from the contract holds on `ℕ` (the namespace `FromContract` there), and a
theorem about `ℕ` holds on every system (the namespace `FromMathlib`
here).

How a theorem about `ℕ` is carried in part 5: state it for `toNat N a`,
`toNat N b` and so on, apply `fromNat N` to both sides, move `fromNat N`
inside the operations by part 2, and remove each `fromNat N (toNat N a)`
by part 4.

This file does not prove the project's own theorem that any two Peano
systems are isomorphic (NAT-001, stage 3). That theorem is about two
arbitrary systems and is proved from the project's recursion theorem. Here
one of the two systems is `ℕ`, and the recursion is Lean's.

The inverse `toNat N` does not compute: it is chosen from the statement
that `fromNat N` reaches every element.

Everything here is proved.

Throughout, `N` is a system of natural numbers, `a`, `b` and `c` are
elements of `N`, and `m`, `n` and `k` are elements of `ℕ`.
-/

namespace AimMathlibValidation.NaturalNumbers

universe u

-- ## 1. The map

/-- The map from `ℕ` into a system of natural numbers: `0` goes to `0`, and
`n + 1` goes to the successor of the image of `n`. -/
def fromNat (N : Type u) [Aim.NaturalNumbers N] : ℕ → N
  | 0 => 0
  | n + 1 => Aim.succ (fromNat N n)

-- ## 2. It respects the structure

theorem fromNat_zero (N : Type u) [Aim.NaturalNumbers N] :
    fromNat N 0 = 0 := by
  rfl

theorem fromNat_succ (N : Type u) [Aim.NaturalNumbers N] (n : ℕ) :
    fromNat N (n + 1) = Aim.succ (fromNat N n) := by
  rfl

theorem fromNat_one (N : Type u) [Aim.NaturalNumbers N] :
    fromNat N 1 = 1 := by
  rfl

theorem fromNat_add (N : Type u) [Aim.NaturalNumbers N] (m n : ℕ) :
    fromNat N (m + n) = fromNat N m + fromNat N n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, fromNat_zero, Aim.IsAddZero.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, fromNat_succ, fromNat_succ,
      Aim.NaturalNumbers.add_succ, ih]

theorem fromNat_mul (N : Type u) [Aim.NaturalNumbers N] (m n : ℕ) :
    fromNat N (m * n) = fromNat N m * fromNat N n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, fromNat_zero, Aim.IsMulZero.mul_zero]
  | succ k ih =>
    rw [Nat.mul_add_one, fromNat_add, fromNat_succ,
      Aim.NaturalNumbers.mul_succ, ih]

-- ## 3. It is a one-to-one correspondence

/-- Every element of `N` is the image of an element of `ℕ`. -/
theorem fromNat_surjective (N : Type u) [Aim.NaturalNumbers N] (a : N) :
    ∃ n : ℕ, fromNat N n = a := by
  refine Aim.NaturalNumbers.zero_induction
    (fun a => ∃ n : ℕ, fromNat N n = a) ?_ ?_ a
  · -- zero
    exact ⟨0, fromNat_zero N⟩
  · -- step
    intro b ih
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [fromNat_succ, hn]

/-- Two elements of `ℕ` with the same image in `N` are equal. -/
theorem fromNat_injective (N : Type u) [Aim.NaturalNumbers N] (m n : ℕ) :
    fromNat N m = fromNat N n → m = n := by
  induction m generalizing n with
  | zero =>
    intro h
    cases n with
    | zero =>
      rfl
    | succ k =>
      rw [fromNat_zero, fromNat_succ] at h
      exact absurd h (Aim.NaturalNumbers.zero_not_succ (fromNat N k))
  | succ j ih =>
    intro h
    cases n with
    | zero =>
      rw [fromNat_zero, fromNat_succ] at h
      exact absurd h.symm (Aim.NaturalNumbers.zero_not_succ (fromNat N j))
    | succ k =>
      rw [fromNat_succ, fromNat_succ] at h
      have hjk := ih k (Aim.PeanoSystem.succ_injective h)
      rw [hjk]

/-- A map from `ℕ` to `N` that respects `0` and the successor is
`fromNat N`. -/
theorem fromNat_unique (N : Type u) [Aim.NaturalNumbers N] (f : ℕ → N)
    (hzero : f 0 = 0) (hsucc : ∀ n : ℕ, f (n + 1) = Aim.succ (f n)) (n : ℕ) :
    f n = fromNat N n := by
  induction n with
  | zero =>
    rw [hzero, fromNat_zero]
  | succ k ih =>
    rw [hsucc, fromNat_succ, ih]

/-- On `Aim.LeanNat` the map is the conversion `fromMathlib` of
`NaturalNumbers.lean`. -/
theorem fromNat_leanNat (n : ℕ) :
    fromNat Aim.LeanNat n = fromMathlib n := by
  have h := fromNat_unique Aim.LeanNat fromMathlib fromMathlib_zero fromMathlib_succ n
  exact h.symm

-- ### The order

theorem fromNat_le (N : Type u) [Aim.NaturalNumbers N] (m n : ℕ) :
    fromNat N m ≤ fromNat N n ↔ m ≤ n := by
  rw [Aim.NaturalNumbers.le_iff_exists_add (fromNat N m) (fromNat N n)]
  constructor
  · -- from `N` to `ℕ`
    intro h
    obtain ⟨d, hd⟩ := h
    obtain ⟨k, hk⟩ := fromNat_surjective N d
    rw [← hk, ← fromNat_add] at hd
    have hn := fromNat_injective N n (m + k) hd
    rw [hn]
    exact Nat.le_add_right m k
  · -- from `ℕ` to `N`
    intro h
    obtain ⟨k, hk⟩ := Nat.le.dest h
    refine ⟨fromNat N k, ?_⟩
    rw [← fromNat_add, hk]

theorem fromNat_lt (N : Type u) [Aim.NaturalNumbers N] (m n : ℕ) :
    fromNat N m < fromNat N n ↔ m < n := by
  rw [Aim.NaturalNumbers.lt_iff_le_not_le (fromNat N m) (fromNat N n),
    fromNat_le, fromNat_le]
  exact Nat.lt_iff_le_and_not_ge.symm

-- ## 4. The inverse

/-- The map from a system of natural numbers back to `ℕ`: the element of
`ℕ` that `fromNat N` sends to `a`. -/
noncomputable def toNat (N : Type u) [Aim.NaturalNumbers N] (a : N) : ℕ :=
  Classical.choose (fromNat_surjective N a)

theorem fromNat_toNat (N : Type u) [Aim.NaturalNumbers N] (a : N) :
    fromNat N (toNat N a) = a := by
  exact Classical.choose_spec (fromNat_surjective N a)

theorem toNat_fromNat (N : Type u) [Aim.NaturalNumbers N] (n : ℕ) :
    toNat N (fromNat N n) = n := by
  apply fromNat_injective N
  rw [fromNat_toNat]

/-- Two elements of `N` with the same image in `ℕ` are equal. -/
theorem toNat_injective (N : Type u) [Aim.NaturalNumbers N] (a b : N) :
    toNat N a = toNat N b → a = b := by
  intro h
  have h' := congrArg (fromNat N) h
  rw [fromNat_toNat, fromNat_toNat] at h'
  exact h'

theorem toNat_zero (N : Type u) [Aim.NaturalNumbers N] :
    toNat N 0 = 0 := by
  apply fromNat_injective N
  rw [fromNat_toNat, fromNat_zero]

theorem toNat_one (N : Type u) [Aim.NaturalNumbers N] :
    toNat N 1 = 1 := by
  apply fromNat_injective N
  rw [fromNat_toNat, fromNat_one]

theorem toNat_succ (N : Type u) [Aim.NaturalNumbers N] (a : N) :
    toNat N (Aim.succ a) = toNat N a + 1 := by
  apply fromNat_injective N
  rw [fromNat_toNat, fromNat_succ, fromNat_toNat]

theorem toNat_add (N : Type u) [Aim.NaturalNumbers N] (a b : N) :
    toNat N (a + b) = toNat N a + toNat N b := by
  apply fromNat_injective N
  rw [fromNat_toNat, fromNat_add, fromNat_toNat, fromNat_toNat]

theorem toNat_mul (N : Type u) [Aim.NaturalNumbers N] (a b : N) :
    toNat N (a * b) = toNat N a * toNat N b := by
  apply fromNat_injective N
  rw [fromNat_toNat, fromNat_mul, fromNat_toNat, fromNat_toNat]

theorem toNat_le (N : Type u) [Aim.NaturalNumbers N] (a b : N) :
    toNat N a ≤ toNat N b ↔ a ≤ b := by
  rw [← fromNat_le N, fromNat_toNat, fromNat_toNat]

theorem toNat_lt (N : Type u) [Aim.NaturalNumbers N] (a b : N) :
    toNat N a < toNat N b ↔ a < b := by
  rw [← fromNat_lt N, fromNat_toNat, fromNat_toNat]

/-- Every system of natural numbers is `ℕ`, relabelled: there are maps in
both directions, each undoing the other, and the one from `ℕ` respects
`0`, the successor, `+`, `*`, `≤` and `<`. -/
theorem exists_isomorphism (N : Type u) [Aim.NaturalNumbers N] :
    ∃ f : ℕ → N, ∃ g : N → ℕ,
      (∀ a : N, f (g a) = a) ∧
      (∀ n : ℕ, g (f n) = n) ∧
      f 0 = 0 ∧
      (∀ n : ℕ, f (n + 1) = Aim.succ (f n)) ∧
      (∀ m n : ℕ, f (m + n) = f m + f n) ∧
      (∀ m n : ℕ, f (m * n) = f m * f n) ∧
      (∀ m n : ℕ, f m ≤ f n ↔ m ≤ n) ∧
      (∀ m n : ℕ, f m < f n ↔ m < n) := by
  exact ⟨fromNat N, toNat N, fromNat_toNat N, toNat_fromNat N, fromNat_zero N,
    fromNat_succ N, fromNat_add N, fromNat_mul N, fromNat_le N, fromNat_lt N⟩

-- ## 5. Theorems of `ℕ`, on any system

/-- An element of `N` and an element of `ℕ` can be added once the second
is sent into `N`. -/
example {N : Type u} [Aim.NaturalNumbers N] (a : N) (n : ℕ) : N :=
  a + fromNat N n

namespace FromMathlib

/-- `Nat.add_comm` on any system. The project proves this itself, as
`Aim.NaturalNumbers.add_comm`; the two are compared below. -/
theorem add_comm {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    a + b = b + a := by
  have h := congrArg (fromNat N) (Nat.add_comm (toNat N a) (toNat N b))
  simp only [fromNat_add, fromNat_toNat] at h
  exact h

/-- `Nat.mul_comm` on any system. Not yet proved from the contract. -/
theorem mul_comm {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    a * b = b * a := by
  have h := congrArg (fromNat N) (Nat.mul_comm (toNat N a) (toNat N b))
  simp only [fromNat_mul, fromNat_toNat] at h
  exact h

/-- `Nat.mul_assoc` on any system. Not yet proved from the contract. -/
theorem mul_assoc {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a * b * c = a * (b * c) := by
  have h := congrArg (fromNat N)
    (Nat.mul_assoc (toNat N a) (toNat N b) (toNat N c))
  simp only [fromNat_mul, fromNat_toNat] at h
  exact h

/-- `Nat.left_distrib` on any system. Not yet proved from the contract. -/
theorem left_distrib {N : Type u} [Aim.NaturalNumbers N] (a b c : N) :
    a * (b + c) = a * b + a * c := by
  have h := congrArg (fromNat N)
    (Nat.left_distrib (toNat N a) (toNat N b) (toNat N c))
  simp only [fromNat_add, fromNat_mul, fromNat_toNat] at h
  exact h

/-- `Nat.lt_add_one` on any system: every number is less than its
successor. Not yet proved from the contract. -/
theorem lt_succ_self {N : Type u} [Aim.NaturalNumbers N] (a : N) :
    a < Aim.succ a := by
  have h := (fromNat_lt N (toNat N a) (toNat N a + 1)).mpr
    (Nat.lt_add_one (toNat N a))
  simp only [fromNat_succ, fromNat_toNat] at h
  exact h

end FromMathlib

-- The theorem carried from `ℕ` and the theorem the project proves from
-- the contract have the same statement.

example {N : Type u} [Aim.NaturalNumbers N] (a b : N) :
    FromMathlib.add_comm a b = Aim.NaturalNumbers.add_comm a b := by
  rfl

end AimMathlibValidation.NaturalNumbers
