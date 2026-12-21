import Aim.ProofTheory.HKAxiomSchemes
import Aim.ProofTheory.Tautology

/-! Checks for the definitions of §1.1 of Ono, *Proof Theory and Algebra in
Logic*: that the notation for formulas parses as the book's does, that a
truth value is computed by the truth tables, and that a proof in HK can be
written. These check definitions, not learner theorem exercises. -/

open Aim

-- ## Notation

-- The numeral `0` is the constant for a contradiction.
example : (0 : Formula) = Formula.falsum := by
  rfl

-- `∼α` abbreviates `α ⟶ 0`.
example (α : Formula) : ∼α = (α ⟶ 0) := by
  rfl

-- `∼` binds more tightly than the other connectives: `α ⋎ ∼β` is `α ⋎ (∼β)`.
example (α β : Formula) : (α ⋎ ∼β) = Formula.or α (Formula.not β) := by
  rfl

-- `⋏` binds more tightly than `⋎`, and `⋎` more tightly than `⟶`.
example (α β γ : Formula) :
    (α ⋏ β ⋎ γ ⟶ α) = Formula.imp (Formula.or (Formula.and α β) γ) α := by
  rfl

-- `⟶` groups to the right.
example (α β γ : Formula) : (α ⟶ β ⟶ γ) = (α ⟶ (β ⟶ γ)) := by
  rfl

-- ## Truth values

-- The book's example, p. 6: with `g(p) = 0` and `g(q) = 1`, the formula
-- `p → (q → p)` has the value `1`. Here `p` is variable 0 and `q` is
-- variable 1.
example :
    (Formula.var 0 ⟶ (Formula.var 1 ⟶ Formula.var 0)).truthValue
      (fun n => match n with
        | 0 => false
        | _ => true) = true := by
  decide

-- Under the same assignment `q → p` has the value `0`.
example :
    (Formula.var 1 ⟶ Formula.var 0).truthValue
      (fun n => match n with
        | 0 => false
        | _ => true) = false := by
  decide

-- ## A proof in HK

-- `α ⟶ α` is provable in HK. This formula is not one of the book's
-- examples; it shows how a proof is written. Line 1 is an instance of
-- scheme 1, line 2 an instance of scheme 2, and line 3 is modus ponens.
example (α : Formula) : HKProvable (α ⟶ α) := by
  have h1 : HKProvable (α ⟶ (α ⟶ α)) :=
    HKProvable.ofAxiom (HKAxiom.leftWeakening α α)
  have h2 : HKProvable ((α ⟶ (α ⟶ α)) ⟶ (α ⟶ α)) :=
    HKProvable.ofAxiom (HKAxiom.contraction α α)
  exact HKProvable.modusPonens h1 h2
