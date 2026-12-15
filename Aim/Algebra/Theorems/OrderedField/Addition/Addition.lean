/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Theorems.Field

/-!
# Addition and order

Ordered-field results, in namespace `Aim`.
-/

namespace Aim

universe u

-- ## Order with addition

/-- Adding the same element on the right preserves `≤`.
The name is Mathlib's: `left` says which summand changes, not the side the element is added on. -/
corollary add_le_add_left {F : Type u} [OrderedField F] {a b : F}
    (hab : a ≤ b) (c : F) : a + c ≤ b + c := by
  have hadd : a + c ≤ b + c := IsAddLEAddLeft.add_le_add_left a b hab c
  exact hadd

/-- Adding the same element on the left preserves `≤`.
The name is Mathlib's: `right` says which summand changes, not the side the element is added on. -/
corollary add_le_add_right {F : Type u} [OrderedField F] {a b : F}
    (hab : a ≤ b) (c : F) : c + a ≤ c + b := by
  have hadd : a + c ≤ b + c := IsAddLEAddLeft.add_le_add_left a b hab c
  rw [IsAddComm.add_comm a c] at hadd
  rw [IsAddComm.add_comm b c] at hadd
  exact hadd

/-- Adding the same element on the right reflects `≤`. -/
lemma le_of_add_le_add_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a + c ≤ b + c) : a ≤ b := by
  have hadd : a + c + (-c) ≤ b + c + (-c) :=
    IsAddLEAddLeft.add_le_add_left (a + c) (b + c) h (-c)
  rw [IsAddAssoc.add_assoc a c (-c)] at hadd
  rw [IsAddAssoc.add_assoc b c (-c)] at hadd
  rw [IsAddNegCancel.add_neg_cancel] at hadd
  rw [add_zero, add_zero]  at hadd -- do two add_zero rw on current
  exact hadd

/-- Adding the same element on the left reflects `≤`. -/
lemma le_of_add_le_add_left {F : Type u} [OrderedField F] {a b c : F}
    (h : c + a ≤ c + b) : a ≤ b := by
  have hadd : -c + (c + a) ≤ -c + (c + b) :=
    add_le_add_right h (-c)
  rw [<-IsAddAssoc.add_assoc (-c) c a] at hadd
  rw [<-IsAddAssoc.add_assoc (-c) c b] at hadd
  rw [neg_add_cancel c] at hadd
  rw [IsZeroAdd.zero_add, IsZeroAdd.zero_add]  at hadd -- do two add_zero rw on current
  exact hadd

/-- Adding two non-strict inequalities preserves `≤`. -/
proposition add_le_add {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have hadd1 : a + c ≤ b + c := add_le_add_left hab c
  have hadd2 : b + c ≤ b + d := add_le_add_right hcd b
  have hle := le_trans hadd1 hadd2
  exact hle

/-- Adding the same element on the right preserves `<`.
The name is Mathlib's: `left` says which summand changes, not the side the element is added on. -/
proposition add_lt_add_left {F : Type u} [OrderedField F] {a b : F}
    (hab : a < b) (c : F) : a + c < b + c := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le] at hab ⊢
  exact ⟨add_le_add_left hab.1 c, fun h => hab.2 (le_of_add_le_add_right h)⟩

/-- Adding the same element on the left preserves `<`.
The name is Mathlib's: `right` says which summand changes, not the side the element is added on. -/
proposition add_lt_add_right {F : Type u} [OrderedField F] {a b : F}
    (hab : a < b) (c : F) : c + a < c + b := by
  have hab_le := le_of_lt hab
  have hsum_le:= add_le_add_right hab_le c
  have hstrict := lt_of_le_not_ge hsum_le
  apply hstrict
  intro hge
  have hba := add_le_add_left hge (-c)
  rw [IsAddComm.add_comm c b] at hba
  rw [IsAddComm.add_comm c a] at hba
  rw [IsAddAssoc.add_assoc] at hba
  rw [IsAddAssoc.add_assoc] at hba
  rw [IsAddNegCancel.add_neg_cancel] at hba
  rw [add_zero] at hba
  rw [add_zero] at hba
  have hne := ne_of_lt hab
  have heq := le_antisymm hab_le hba
  exact hne heq

/-- Adding the same element on the right reflects `<`. -/
lemma lt_of_add_lt_add_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a + c < b + c) : a < b := by
  have hab := add_lt_add_left h (-c)
  rw [IsAddAssoc.add_assoc, IsAddNegCancel.add_neg_cancel, add_zero] at hab
  rw [IsAddAssoc.add_assoc, IsAddNegCancel.add_neg_cancel, add_zero] at hab
  exact hab

/-- Adding the same element on the left reflects `<`. -/
lemma lt_of_add_lt_add_left {F : Type u} [OrderedField F] {a b c : F}
    (h : c + a < c + b) : a < b := by
  have hab := add_lt_add_right h (-c)
  rw [<-IsAddAssoc.add_assoc] at hab
  rw [<-IsAddAssoc.add_assoc] at hab
  rw [neg_add_cancel, zero_add] at hab
  rw [zero_add] at hab
  exact hab

/-- Adding two strict inequalities preserves `<`. -/
proposition add_lt_add {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have hadd1 : a + c < b + c := add_lt_add_left hab c
  have hadd2 : b + c < b + d := add_lt_add_right hcd b
  exact lt_trans hadd1 hadd2

-- ## Mixed sums and the two-way forms
--
-- Throughout, `F` is an ordered field and `a`, `b`, `c`, `d` are elements
-- of `F`.

/-- Adding a non-strict and a strict inequality gives a strict one.

  ∀ a b c d : F,  a ≤ b → c < d → a + c < b + d -/
lemma add_lt_add_of_le_of_lt {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  have hadd1 : a + c ≤ b + c := add_le_add_left hab c
  have hadd2 : b + c < b + d := add_lt_add_right hcd b
  exact lt_of_le_of_lt hadd1 hadd2

/-- Adding a strict and a non-strict inequality gives a strict one.

  ∀ a b c d : F,  a < b → c ≤ d → a + c < b + d -/
lemma add_lt_add_of_lt_of_le {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have hadd1 : a + c < b + c := add_lt_add_left hab c
  have hadd2 : b + c ≤ b + d := add_le_add_right hcd b
  exact lt_of_lt_of_le hadd1 hadd2

/-- The same element added on the left can be cancelled from `≤`, both ways.

  ∀ a b c : F,  a + b ≤ a + c ↔ b ≤ c -/
lemma add_le_add_iff_left {F : Type u} [OrderedField F] (a : F) {b c : F} :
    a + b ≤ a + c ↔ b ≤ c := by
  constructor
  · intro h
    exact le_of_add_le_add_left h
  · intro h
    exact add_le_add_right h a

/-- The same element added on the right can be cancelled from `≤`, both ways.

  ∀ a b c : F,  b + a ≤ c + a ↔ b ≤ c -/
lemma add_le_add_iff_right {F : Type u} [OrderedField F] (a : F) {b c : F} :
    b + a ≤ c + a ↔ b ≤ c := by
  constructor
  · intro h
    exact le_of_add_le_add_right h
  · intro h
    exact add_le_add_left h a

/-- The same element added on the left can be cancelled from `<`, both ways.

  ∀ a b c : F,  a + b < a + c ↔ b < c -/
lemma add_lt_add_iff_left {F : Type u} [OrderedField F] (a : F) {b c : F} :
    a + b < a + c ↔ b < c := by
  constructor
  · intro h
    exact lt_of_add_lt_add_left h
  · intro h
    exact add_lt_add_right h a

/-- The same element added on the right can be cancelled from `<`, both ways.

  ∀ a b c : F,  b + a < c + a ↔ b < c -/
lemma add_lt_add_iff_right {F : Type u} [OrderedField F] (a : F) {b c : F} :
    b + a < c + a ↔ b < c := by
  constructor
  · intro h
    exact lt_of_add_lt_add_right h
  · intro h
    exact add_lt_add_left h a

end Aim
