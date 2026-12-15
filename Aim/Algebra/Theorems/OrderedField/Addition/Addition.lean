/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.Field
import Aim.Algebra.Theorems.OrderedField.Satisfies.IsOrderedAddMonoid

/-!
# Addition and order

Results for an ordered commutative monoid with cancellation, in namespace
`Aim`:

    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X]

There is no `-c` here, so the natural numbers have every lemma of this
file. An abelian group has cancellation, and an ordered field is an ordered
abelian group by the certificate imported above, so the lemmas apply to
both under the same names.

Where a proof over an ordered field would add `-c` to both sides, the proof
here cancels `c`. The law that does it is
`IsOrderedCancelAddMonoid.le_of_add_le_add_left`: `c + a ≤ c + b → a ≤ b`.
It is proved once, from cancellation for `=` and the totality of the order,
in `Aim/Algebra/Theorems/Ordered.lean`.
-/

namespace Aim

universe u

-- ## Order with addition

/-- Adding the same element on the right preserves `≤`.
The name is Mathlib's: `left` says which summand changes, not the side the element is added on. -/
corollary add_le_add_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (hab : a ≤ b) (c : X) : a + c ≤ b + c := by
  have hadd : a + c ≤ b + c := IsOrderedAddMonoid.add_le_add_left a b hab c
  exact hadd

/-- Adding the same element on the left preserves `≤`.
The name is Mathlib's: `right` says which summand changes, not the side the element is added on. -/
corollary add_le_add_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (hab : a ≤ b) (c : X) : c + a ≤ c + b := by
  have hadd : a + c ≤ b + c := IsOrderedAddMonoid.add_le_add_left a b hab c
  rw [IsAddComm.add_comm a c] at hadd
  rw [IsAddComm.add_comm b c] at hadd
  exact hadd

/-- Adding the same element on the right reflects `≤`. -/
lemma le_of_add_le_add_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (h : a + c ≤ b + c) : a ≤ b := by
  -- Write `c` in front on both sides: `c + a ≤ c + b`.
  rw [IsAddComm.add_comm a c] at h
  rw [IsAddComm.add_comm b c] at h
  -- Cancel `c`.
  have hab : a ≤ b := IsOrderedCancelAddMonoid.le_of_add_le_add_left c a b h
  exact hab

/-- Adding the same element on the left reflects `≤`. -/
lemma le_of_add_le_add_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (h : c + a ≤ c + b) : a ≤ b := by
  -- This is the law of an ordered monoid with cancellation.
  have hab : a ≤ b := IsOrderedCancelAddMonoid.le_of_add_le_add_left c a b h
  exact hab

/-- Adding two non-strict inequalities preserves `≤`. -/
proposition add_le_add {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have hadd1 : a + c ≤ b + c := add_le_add_left hab c
  have hadd2 : b + c ≤ b + d := add_le_add_right hcd b
  have hle := le_trans hadd1 hadd2
  exact hle

/-- Adding the same element on the right preserves `<`.
The name is Mathlib's: `left` says which summand changes, not the side the element is added on. -/
proposition add_lt_add_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (hab : a < b) (c : X) : a + c < b + c := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at hab ⊢
  exact ⟨add_le_add_left hab.1 c, fun h => hab.2 (le_of_add_le_add_right h)⟩

/-- Adding the same element on the left preserves `<`.
The name is Mathlib's: `right` says which summand changes, not the side the element is added on. -/
proposition add_lt_add_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b : X}
    (hab : a < b) (c : X) : c + a < c + b := by
  have hab_le := le_of_lt hab
  have hsum_le:= add_le_add_right hab_le c
  have hstrict := lt_of_le_not_ge hsum_le
  apply hstrict
  intro hge
  -- Cancel `c` from `c + b ≤ c + a`.
  have hba : b ≤ a := le_of_add_le_add_left hge
  have hne := ne_of_lt hab
  have heq := le_antisymm hab_le hba
  exact hne heq

/-- Adding the same element on the right reflects `<`. -/
lemma lt_of_add_lt_add_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (h : a + c < b + c) : a < b := by
  -- `x < y` is `x ≤ y` and not `y ≤ x`, in the hypothesis and in the goal.
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at h ⊢
  constructor
  · -- Cancel `c` from `a + c ≤ b + c`.
    exact le_of_add_le_add_right h.1
  · -- If `b ≤ a`, adding `c` gives `b + c ≤ a + c`, which `h` denies.
    intro hba
    have hsum : b + c ≤ a + c := add_le_add_left hba c
    exact h.2 hsum

/-- Adding the same element on the left reflects `<`. -/
lemma lt_of_add_lt_add_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c : X}
    (h : c + a < c + b) : a < b := by
  -- `x < y` is `x ≤ y` and not `y ≤ x`, in the hypothesis and in the goal.
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at h ⊢
  constructor
  · -- Cancel `c` from `c + a ≤ c + b`.
    exact le_of_add_le_add_left h.1
  · -- If `b ≤ a`, adding `c` gives `c + b ≤ c + a`, which `h` denies.
    intro hba
    have hsum : c + b ≤ c + a := add_le_add_right hba c
    exact h.2 hsum

/-- Adding two strict inequalities preserves `<`. -/
proposition add_lt_add {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have hadd1 : a + c < b + c := add_lt_add_left hab c
  have hadd2 : b + c < b + d := add_lt_add_right hcd b
  exact lt_trans hadd1 hadd2

-- ## Mixed sums and the two-way forms
--
-- Throughout, `X` is an ordered monoid with cancellation and `a`, `b`, `c`, `d` are elements
-- of `X`.

/-- Adding a non-strict and a strict inequality gives a strict one.

  ∀ a b c d : X,  a ≤ b → c < d → a + c < b + d -/
lemma add_lt_add_of_le_of_lt {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  have hadd1 : a + c ≤ b + c := add_le_add_left hab c
  have hadd2 : b + c < b + d := add_lt_add_right hcd b
  exact lt_of_le_of_lt hadd1 hadd2

/-- Adding a strict and a non-strict inequality gives a strict one.

  ∀ a b c d : X,  a < b → c ≤ d → a + c < b + d -/
lemma add_lt_add_of_lt_of_le {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] {a b c d : X}
    (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have hadd1 : a + c < b + c := add_lt_add_left hab c
  have hadd2 : b + c ≤ b + d := add_le_add_right hcd b
  exact lt_of_lt_of_le hadd1 hadd2

/-- The same element added on the left can be cancelled from `≤`, both ways.

  ∀ a b c : X,  a + b ≤ a + c ↔ b ≤ c -/
lemma add_le_add_iff_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    a + b ≤ a + c ↔ b ≤ c := by
  constructor
  · intro h
    exact le_of_add_le_add_left h
  · intro h
    exact add_le_add_right h a

/-- The same element added on the right can be cancelled from `≤`, both ways.

  ∀ a b c : X,  b + a ≤ c + a ↔ b ≤ c -/
lemma add_le_add_iff_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    b + a ≤ c + a ↔ b ≤ c := by
  constructor
  · intro h
    exact le_of_add_le_add_right h
  · intro h
    exact add_le_add_left h a

/-- The same element added on the left can be cancelled from `<`, both ways.

  ∀ a b c : X,  a + b < a + c ↔ b < c -/
lemma add_lt_add_iff_left {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    a + b < a + c ↔ b < c := by
  constructor
  · intro h
    exact lt_of_add_lt_add_left h
  · intro h
    exact add_lt_add_right h a

/-- The same element added on the right can be cancelled from `<`, both ways.

  ∀ a b c : X,  b + a < c + a ↔ b < c -/
lemma add_lt_add_iff_right {X : Type u}
    [AddCancelCommMonoid X] [LinearOrder X] [IsOrderedAddMonoid X] (a : X) {b c : X} :
    b + a < c + a ↔ b < c := by
  constructor
  · intro h
    exact lt_of_add_lt_add_right h
  · intro h
    exact add_lt_add_left h a

end Aim
