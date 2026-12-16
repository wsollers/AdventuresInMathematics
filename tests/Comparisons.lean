import Aim.OrderTheory.Orders.Comparisons
import Aim.Algebra.Structures.Field

/-! The two comparison tables: each line is read off by its name. -/

universe u

namespace ComparisonsTests

-- ## Two elements, in a total order

example {F : Type u} [Aim.TotalOrder F] (a b : F) (h : ¬ a < b) : b ≤ a := by
  exact (Aim.comparisons a b).not_lt.mp h

example {F : Type u} [Aim.TotalOrder F] (a b : F) (h : a ≤ b) : a < b ∨ a = b := by
  exact (Aim.comparisons a b).le_iff_lt_or_eq.mp h

example {F : Type u} [Aim.TotalOrder F] (a b : F) (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  exact (Aim.comparisons a b).le_antisymm_iff.mpr ⟨hab, hba⟩

example {F : Type u} [Aim.TotalOrder F] (a b : F) (h : a > b) : b < a := by
  exact (Aim.comparisons a b).gt_iff_lt.mp h

-- The three cases, by the line of trichotomy.
example {F : Type u} [Aim.TotalOrder F] (a b : F) : a ≤ b ∨ b ≤ a := by
  rcases (Aim.comparisons a b).lt_trichotomy with hlt | heq | hgt
  . exact Or.inl ((Aim.comparisons a b).le_iff_lt_or_eq.mpr (Or.inl hlt))
  . exact Or.inl ((Aim.comparisons a b).le_iff_lt_or_eq.mpr (Or.inr heq))
  . exact Or.inr ((Aim.comparisons b a).le_iff_lt_or_eq.mpr (Or.inl hgt))

-- An ordered field is a total order, so the table is there.
example {F : Type u} [Aim.OrderedField F] (a b : F) (h : ¬ a ≤ b) : b < a := by
  exact (Aim.comparisons a b).not_le.mp h

-- ## Three elements, in a preorder

-- Strict wins.
example {F : Type u} [Aim.Preorder F] (a b c : F) (hab : a < b) (hbc : b ≤ c) : a < c := by
  exact (Aim.comparisonChains a b c).lt_of_lt_of_le hab hbc

example {F : Type u} [Aim.Preorder F] (a b c : F) (hab : a ≤ b) (hbc : b < c) : a < c := by
  exact (Aim.comparisonChains a b c).lt_of_le_of_lt hab hbc

-- A link of equality changes nothing.
example {F : Type u} [Aim.Preorder F] (a b c : F) (hab : a = b) (hbc : b ≤ c) : a ≤ c := by
  exact (Aim.comparisonChains a b c).le_of_eq_of_le hab hbc

-- The chain table needs no totality: it is there for a partial order.
example {F : Type u} [Aim.PartialOrder F] (a b c : F) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  exact (Aim.comparisonChains a b c).le_trans hab hbc

end ComparisonsTests
