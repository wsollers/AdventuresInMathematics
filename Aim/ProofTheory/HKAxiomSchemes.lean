/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.ProofTheory.Formula

/-!
# The Hilbert-style system HK

Source: Hiroakira Ono, *Proof Theory and Algebra in Logic* (Springer, 2019),
§1.1 "Prologue", pp. 4–5.

HK is a Hilbert-style system for classical propositional logic. It has one
rule, modus ponens (from `α` and `α ⟶ β` infer `β`), and twelve axiom
schemes. Every instance of a scheme is an axiom.

The file has three layers.

1. Each axiom scheme is a function from formulas to a formula. An instance
   of the scheme is a value of the function.
2. `HKAxiom φ` says that `φ` is an axiom of HK: an instance of one of the
   twelve schemes.
3. `HKProvable φ` says that `φ` is provable in HK: it is derived from the
   axioms by modus ponens.

| No. | Scheme | Function | Name in the book |
| --- | --- | --- | --- |
| 1 | `α ⟶ (β ⟶ α)` | `Formula.leftWeakening` | left-weakening axioms |
| 2 | `(α ⟶ (α ⟶ γ)) ⟶ (α ⟶ γ)` | `Formula.contraction` | contraction axioms |
| 3 | `(α ⟶ (β ⟶ γ)) ⟶ (β ⟶ (α ⟶ γ))` | `Formula.exchange` | exchange axioms |
| 4 | `0 ⟶ α` | `Formula.exFalso` | |
| 5 | `(α ⟶ β) ⟶ ((γ ⟶ α) ⟶ (γ ⟶ β))` | `Formula.composition` | |
| 6 | `(α ⟶ γ) ⟶ ((β ⟶ γ) ⟶ ((α ⋎ β) ⟶ γ))` | `Formula.orElim` | |
| 7 | `α ⟶ (α ⋎ β)` | `Formula.orIntroLeft` | |
| 8 | `β ⟶ (α ⋎ β)` | `Formula.orIntroRight` | |
| 9 | `(γ ⟶ α) ⟶ ((γ ⟶ β) ⟶ (γ ⟶ (α ⋏ β)))` | `Formula.andIntro` | |
| 10 | `(α ⋏ β) ⟶ α` | `Formula.andElimLeft` | |
| 11 | `(α ⋏ β) ⟶ β` | `Formula.andElimRight` | |
| 12 | `∼∼α ⟶ α` | `Formula.doubleNegation` | the law of double negation |

The book names schemes 1, 2, 3 and 12. The names of schemes 4 to 11 are
this project's.

The arguments of each function are the letters of its scheme in
alphabetical order: `Formula.orElim α β γ`, `Formula.andIntro α β γ`.

A step of a proof in HK is written in one of two ways.

* An axiom: `HKProvable.ofAxiom (HKAxiom.leftWeakening α β)` is a proof of
  `HKProvable (α ⟶ (β ⟶ α))`.
* Modus ponens: from `hα : HKProvable α` and `hαβ : HKProvable (α ⟶ β)`,
  `HKProvable.modusPonens hα hαβ` is a proof of `HKProvable β`.

The system HJ for intuitionistic logic is HK without scheme 12 (§1.4, p. 20).
It is not declared here.
-/

namespace Aim

namespace Formula

/-- Scheme 1, the left-weakening axioms: `α ⟶ (β ⟶ α)`. -/
def leftWeakening (α β : Formula) : Formula :=
  α ⟶ (β ⟶ α)

/-- Scheme 2, the contraction axioms: `(α ⟶ (α ⟶ γ)) ⟶ (α ⟶ γ)`. -/
def contraction (α γ : Formula) : Formula :=
  (α ⟶ (α ⟶ γ)) ⟶ (α ⟶ γ)

/-- Scheme 3, the exchange axioms: `(α ⟶ (β ⟶ γ)) ⟶ (β ⟶ (α ⟶ γ))`. -/
def exchange (α β γ : Formula) : Formula :=
  (α ⟶ (β ⟶ γ)) ⟶ (β ⟶ (α ⟶ γ))

/-- Scheme 4: `0 ⟶ α`. -/
def exFalso (α : Formula) : Formula :=
  0 ⟶ α

/-- Scheme 5: `(α ⟶ β) ⟶ ((γ ⟶ α) ⟶ (γ ⟶ β))`. -/
def composition (α β γ : Formula) : Formula :=
  (α ⟶ β) ⟶ ((γ ⟶ α) ⟶ (γ ⟶ β))

/-- Scheme 6: `(α ⟶ γ) ⟶ ((β ⟶ γ) ⟶ ((α ⋎ β) ⟶ γ))`. -/
def orElim (α β γ : Formula) : Formula :=
  (α ⟶ γ) ⟶ ((β ⟶ γ) ⟶ ((α ⋎ β) ⟶ γ))

/-- Scheme 7: `α ⟶ (α ⋎ β)`. -/
def orIntroLeft (α β : Formula) : Formula :=
  α ⟶ (α ⋎ β)

/-- Scheme 8: `β ⟶ (α ⋎ β)`. -/
def orIntroRight (α β : Formula) : Formula :=
  β ⟶ (α ⋎ β)

/-- Scheme 9: `(γ ⟶ α) ⟶ ((γ ⟶ β) ⟶ (γ ⟶ (α ⋏ β)))`. -/
def andIntro (α β γ : Formula) : Formula :=
  (γ ⟶ α) ⟶ ((γ ⟶ β) ⟶ (γ ⟶ (α ⋏ β)))

/-- Scheme 10: `(α ⋏ β) ⟶ α`. -/
def andElimLeft (α β : Formula) : Formula :=
  (α ⋏ β) ⟶ α

/-- Scheme 11: `(α ⋏ β) ⟶ β`. -/
def andElimRight (α β : Formula) : Formula :=
  (α ⋏ β) ⟶ β

/-- Scheme 12, the law of double negation: `∼∼α ⟶ α`. -/
def doubleNegation (α : Formula) : Formula :=
  ∼∼α ⟶ α

end Formula

/-- `HKAxiom φ`: the formula `φ` is an axiom of HK, an instance of one of
the twelve axiom schemes. -/
inductive HKAxiom : Formula → Prop where
  /-- Every instance of scheme 1 is an axiom. -/
  | leftWeakening (α β : Formula) : HKAxiom (Formula.leftWeakening α β)
  /-- Every instance of scheme 2 is an axiom. -/
  | contraction (α γ : Formula) : HKAxiom (Formula.contraction α γ)
  /-- Every instance of scheme 3 is an axiom. -/
  | exchange (α β γ : Formula) : HKAxiom (Formula.exchange α β γ)
  /-- Every instance of scheme 4 is an axiom. -/
  | exFalso (α : Formula) : HKAxiom (Formula.exFalso α)
  /-- Every instance of scheme 5 is an axiom. -/
  | composition (α β γ : Formula) : HKAxiom (Formula.composition α β γ)
  /-- Every instance of scheme 6 is an axiom. -/
  | orElim (α β γ : Formula) : HKAxiom (Formula.orElim α β γ)
  /-- Every instance of scheme 7 is an axiom. -/
  | orIntroLeft (α β : Formula) : HKAxiom (Formula.orIntroLeft α β)
  /-- Every instance of scheme 8 is an axiom. -/
  | orIntroRight (α β : Formula) : HKAxiom (Formula.orIntroRight α β)
  /-- Every instance of scheme 9 is an axiom. -/
  | andIntro (α β γ : Formula) : HKAxiom (Formula.andIntro α β γ)
  /-- Every instance of scheme 10 is an axiom. -/
  | andElimLeft (α β : Formula) : HKAxiom (Formula.andElimLeft α β)
  /-- Every instance of scheme 11 is an axiom. -/
  | andElimRight (α β : Formula) : HKAxiom (Formula.andElimRight α β)
  /-- Every instance of scheme 12 is an axiom. -/
  | doubleNegation (α : Formula) : HKAxiom (Formula.doubleNegation α)

/-- `HKProvable φ`: the formula `φ` is provable in HK. It is derived by
starting with the axioms and applying modus ponens repeatedly. -/
inductive HKProvable : Formula → Prop where
  /-- Every axiom of HK is provable in HK. -/
  | ofAxiom {φ : Formula} : HKAxiom φ → HKProvable φ
  /-- Modus ponens: `β` is derived from `α` and `α ⟶ β`. -/
  | modusPonens {α β : Formula} : HKProvable α → HKProvable (α ⟶ β) → HKProvable β

end Aim
