/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# The Hilbert-style system HK: axiom schemes

Placeholder. This file has no declarations and no imports yet. What goes
here is to be written in by the user.

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.1 "Prologue", pp. 4–5.

HK is a Hilbert-style system for classical propositional logic. It has one
rule, modus ponens (from `α` and `α → β` infer `β`), and the twelve axiom
schemes below. Every instance of a scheme is an axiom. In this section of
the book `¬α` abbreviates `α → 0`, where `0` is the logical constant for a
contradiction.

| No. | Scheme | Name in the book |
| --- | --- | --- |
| 1 | `α → (β → α)` | left-weakening axioms |
| 2 | `(α → (α → γ)) → (α → γ)` | contraction axioms |
| 3 | `(α → (β → γ)) → (β → (α → γ))` | exchange axioms |
| 4 | `0 → α` | |
| 5 | `(α → β) → ((γ → α) → (γ → β))` | |
| 6 | `(α → γ) → ((β → γ) → ((α ∨ β) → γ))` | |
| 7 | `α → (α ∨ β)` | |
| 8 | `β → (α ∨ β)` | |
| 9 | `(γ → α) → ((γ → β) → (γ → (α ∧ β)))` | |
| 10 | `(α ∧ β) → α` | |
| 11 | `(α ∧ β) → β` | |
| 12 | `¬¬α → α` | the law of double negation |

The system HJ for intuitionistic logic is HK without scheme 12 (§1.4, p. 20).
-/

namespace Aim

end Aim
