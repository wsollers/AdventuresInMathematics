/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.OrderTheory.Orders.PartialOrder

/-!
# Total Orders

The four non-strict order laws are the mathematical contract of `TotalOrder`;
the strict comparison is linked to it by one further law. Decidability is a
separate computational requirement, `LEDecidable`, which is what `max` and
`min` branch on.
-/

namespace Aim

universe u

/-- A total order, with strict comparison linked to non-strict comparison.

Totality is added to the inherited partial order. Strict comparison and its
linking law are inherited from Preorder. Decidability is supplied separately
by `LEDecidable`. -/
class TotalOrder (X : Type u)
    extends PartialOrder X, IsLETotal X

-- Consequences of totality

/-- If the reverse strict comparison fails, the forward non-strict comparison holds. -/
lemma le_of_not_gt {F : Type u} [TotalOrder F] {a b : F} (h : ¬ b < a) : a ≤ b := by
  rcases IsLETotal.le_total a b with hab | hba
  . exact hab
  . by_cases hab : a <= b
    . exact hab
    . have hlt : b < a := (IsLTIffLENotLE.lt_iff_le_not_le b a).mpr ⟨hba, hab⟩
      exact False.elim (h hlt)

/-- If the reverse non-strict comparison fails, the forward strict comparison holds. -/
lemma lt_of_not_ge {F : Type u} [TotalOrder F] {a b : F} (h : ¬ b ≤ a) : a < b := by
  rw [IsLTIffLENotLE.lt_iff_le_not_le]
  constructor
  . -- a ≤ b, by totality
    rcases IsLETotal.le_total a b with hab | hba
    . exact hab
    · have hContra : False := h hba
      cases hContra
  . -- ¬ b ≤ a is the hypothesis
    exact h

/-- At least one of `a < b`, `a = b`, and `b < a` holds. That no two hold
together is `lt_trichotomy_exclusive`. -/
theorem lt_trichotomy {F : Type u} [TotalOrder F] (a b : F) :
    a < b ∨ a = b ∨ b < a := by
  rcases IsLETotal.le_total a b with hab | hba
  · rcases lt_or_eq_of_le hab with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (Or.inl heq)
  · rcases lt_or_eq_of_le hba with hlt | heq
    · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inl heq.symm)

/-- Exactly one of `a < b`, `a = b` and `b < a` holds. The three cases are
written out, each with the other two denied, as in `IsLTTrichotomy`.
Zorich, *Mathematical Analysis I*, §2.1.2 d.1°.

  ∀ a b : F,  (a < b ∧ a ≠ b ∧ ¬b < a) ∨ (¬a < b ∧ a = b ∧ ¬b < a)
      ∨ (¬a < b ∧ a ≠ b ∧ b < a) -/
theorem lt_trichotomy_exclusive {F : Type u} [TotalOrder F] (a b : F) :
    (a < b ∧ a ≠ b ∧ ¬b < a) ∨ (¬a < b ∧ a = b ∧ ¬b < a)
        ∨ (¬a < b ∧ a ≠ b ∧ b < a) := by
    sorry

/-- Failure of a non-strict comparison is the reverse strict comparison. -/
lemma not_le {F : Type u} [TotalOrder F] (a b : F) : ¬ a ≤ b ↔ b < a := by
  constructor
  . -- (⇒) from ¬ a ≤ b to b < a
    intro h
    exact lt_of_not_ge h
  . -- (⇐) from b < a to ¬ a ≤ b
    intro h
    have hba := le_of_lt h
    exact  not_le_of_gt h

/-- Failure of a strict comparison is the reverse non-strict comparison. -/
lemma not_lt {F : Type u} [TotalOrder F] (a b : F) : ¬ a < b ↔ b ≤ a := by
  constructor
  . -- (⇒) from ¬ a < b to b ≤ a
    intro h
    exact le_of_not_gt h
  . -- (⇐) from b ≤ a to ¬ a < b
    intro h
    have hnlt := not_lt_of_ge h
    exact hnlt

-- `push_neg` uses these two: it turns `¬ a ≤ b` into `b < a` and `¬ a < b`
-- into `b ≤ a`.
attribute [push] not_le not_lt

-- ## Dichotomy, and strict order from `≠`
--
-- Statements to prove. Throughout, `F` is a total order and `a`, `b` are
-- elements of `F`.

/-- Any two elements: the first is strictly less, or the second is at most
the first.

  ∀ a b : F,  a < b ∨ b ≤ a -/
lemma lt_or_ge {F : Type u} [TotalOrder F] (a b : F) : a < b ∨ b ≤ a := by
  have hans : a ≤ b ∨ b ≤ a := by
      exact le_total a b
  rcases hans with hab | hba
  . -- We know a ≤ b. Check the reverse comparison.
    by_cases hba : b ≤ a
    . exact Or.inr hba
    . exact Or.inl (lt_of_le_not_ge hab hba)
  . -- We already have b ≤ a.
    exact Or.inr hba

/-- Any two elements: the first is at most the second, or the second is
strictly less.

  ∀ a b : F,  a ≤ b ∨ b < a -/
lemma le_or_gt {F : Type u} [TotalOrder F] (a b : F) : a ≤ b ∨ b < a := by
  rcases lt_or_ge b a with hba | hab
  . -- hba : b < a proves the right side.
    exact Or.inr hba
  . -- hab : a ≤ b proves the left side.
    exact Or.inl hab

/-- In a total order a strict inequality is one fact: the reverse non-strict
comparison fails.

  ∀ a b : F,  a < b ↔ ¬ b ≤ a -/
lemma lt_iff_not_ge {F : Type u} [TotalOrder F] {a b : F} : a < b ↔ ¬ b ≤ a := by
  constructor
  . -- (⇒) A strict inequality rules out the reverse comparison.
    intro hab
    exact not_le_of_gt hab
  . -- (⇐) The reverse comparison fails, so a < b.
    intro hba
    exact lt_of_not_ge hba

/-- Unequal elements are strictly ordered one way or the other.

  ∀ a b : F,  a ≠ b → a < b ∨ b < a -/
lemma lt_or_gt_of_ne {F : Type u} [TotalOrder F] {a b : F}
    (h : a ≠ b) : a < b ∨ b < a := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  . exact Or.inl hlt
  . exact False.elim (h heq)
  . exact Or.inr hgt

/-- Two elements are unequal exactly when one is strictly less than the other.

  ∀ a b : F,  a ≠ b ↔ a < b ∨ b < a -/
lemma ne_iff_lt_or_gt {F : Type u} [TotalOrder F] {a b : F} :
    a ≠ b ↔ a < b ∨ b < a := by
  constructor
  . -- (⇒) Unequal elements are strictly ordered.
    intro hne
    exact lt_or_gt_of_ne hne
  . -- (⇐) Either strict comparison rules out equality.
    intro h
    rcases h with hlt | hgt
    . exact ne_of_lt hlt
    . exact ne_of_gt hgt

end Aim
