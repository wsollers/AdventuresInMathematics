/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.ProofTheory.HKAxiomSchemes
import Aim.ProofTheory.Tautology

/-!
# Theorems about HK: Example 1.1 and Lemma 1.1

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.1 "Prologue", pp. 5–6.

Statements are exercises for the learner, in the order of the book. Each
docstring gives the place in the book and the book's own hint.

| Statement | The book |
| --- | --- |
| `HKProvable.trans` | used without a name in Example 1.1 |
| `HKProvable.imp_trans` | Example 1.1 (1), the formula in the middle |
| `HKProvable.contraposition` | Example 1.1 (1) |
| `HKProvable.not_em_imp_not_not` | Example 1.1 (2), the formula in the middle |
| `HKProvable.not_em_imp` | Example 1.1 (2) |
| `HKProvable.not_em_imp_em` | Example 1.1 (2), the last formula |
| `HKProvable.not_imp_self` | Example 1.1 (3) |
| `HKProvable.excluded_middle` | Example 1.1 (4) |
| `HKAxiom.isTautology` | Lemma 1.1, step (1) |
| `Formula.IsTautology.modusPonens` | Lemma 1.1, step (2) |
| `HKProvable.isTautology` | Lemma 1.1 |
-/

namespace Aim

namespace HKProvable

/-! ## Example 1.1 -/

/-- If `α ⟶ β` and `β ⟶ γ` are provable in HK, then `α ⟶ γ` is provable in
HK. The book uses this step in Example 1.1 without stating it, so the hint
is this project's: scheme 5 is the one that joins two implications. -/
theorem trans {α β γ : Formula}
    (hαβ : HKProvable (α ⟶ β)) (hβγ : HKProvable (β ⟶ γ)) :
    HKProvable (α ⟶ γ) := by
  sorry

/-- Example 1.1 (1), the formula in the middle:
`(γ ⟶ α) ⟶ ((α ⟶ β) ⟶ (γ ⟶ β))` is provable in HK. The book: apply modus
ponens to scheme 5 and an instance of scheme 3. -/
theorem imp_trans (α β γ : Formula) :
    HKProvable ((γ ⟶ α) ⟶ ((α ⟶ β) ⟶ (γ ⟶ β))) := by
  sorry

/-- Example 1.1 (1): `(γ ⟶ α) ⟶ (∼α ⟶ ∼γ)` is provable in HK. The book:
take the constant `0` for `β` in `imp_trans`. -/
theorem contraposition (α γ : Formula) :
    HKProvable ((γ ⟶ α) ⟶ (∼α ⟶ ∼γ)) := by
  sorry

/-- Example 1.1 (2), the formula in the middle: `∼(α ⋎ ∼α) ⟶ ∼∼α` is
provable in HK. The book: take `∼α` for `β` in scheme 8, then use
`contraposition`. -/
theorem not_em_imp_not_not (α : Formula) :
    HKProvable (∼(α ⋎ ∼α) ⟶ ∼∼α) := by
  sorry

/-- Example 1.1 (2): `∼(α ⋎ ∼α) ⟶ α` is provable in HK. The book: use the
law of double negation and `imp_trans`. -/
theorem not_em_imp (α : Formula) :
    HKProvable (∼(α ⋎ ∼α) ⟶ α) := by
  sorry

/-- Example 1.1 (2), the last formula: `∼(α ⋎ ∼α) ⟶ (α ⋎ ∼α)` is provable
in HK. The book: use scheme 7 as well. -/
theorem not_em_imp_em (α : Formula) :
    HKProvable (∼(α ⋎ ∼α) ⟶ (α ⋎ ∼α)) := by
  sorry

/-- Example 1.1 (3): `(∼δ ⟶ δ) ⟶ δ` is provable in HK. The book: `imp_trans`
gives `(∼δ ⟶ δ) ⟶ (∼δ ⟶ (∼δ ⟶ 0))`, since `∼δ` abbreviates `δ ⟶ 0`; then
a contraction axiom; then the law of double negation. -/
theorem not_imp_self (δ : Formula) :
    HKProvable ((∼δ ⟶ δ) ⟶ δ) := by
  sorry

/-- Example 1.1 (4), the law of excluded middle: `α ⋎ ∼α` is provable in
HK. The book: take `α ⋎ ∼α` for `δ` in `not_imp_self` and use
`not_em_imp_em`. -/
theorem excluded_middle (α : Formula) :
    HKProvable (α ⋎ ∼α) := by
  sorry

end HKProvable

/-! ## Lemma 1.1 -/

/-- Lemma 1.1, step (1): every axiom of HK is a tautology. -/
theorem HKAxiom.isTautology {φ : Formula}
    (h : HKAxiom φ) :
    φ.IsTautology := by
  sorry

/-- Lemma 1.1, step (2): if `α` and `α ⟶ β` are tautologies, then `β` is a
tautology. -/
theorem Formula.IsTautology.modusPonens {α β : Formula}
    (hα : α.IsTautology) (hαβ : (α ⟶ β).IsTautology) :
    β.IsTautology := by
  sorry

/-- Lemma 1.1: every formula that is provable in HK is a tautology. -/
theorem HKProvable.isTautology {φ : Formula}
    (h : HKProvable φ) :
    φ.IsTautology := by
  sorry

end Aim
