/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

import Aim.OrderTheory.Orders.PartialOrder
import Aim.OrderTheory.Monotone
import Aim.OrderTheory.Inclusion
import Parked.FormalConceptAnalysis.CompleteLattice

/-!
# Antitone Galois connections

Ganter and Wille, §0.4. The adjunction in Proposition 4 is equivalent to
the two order reversals and the two extensive composites of Definition 16.
-/

namespace Aim

universe u v

/-- **Definition 16 and Proposition 4 (Antitone Galois Connection)**:
    A pair `(φ, ψ)` between posets `P` and `Q` such that `y ≤ φ x ↔ x ≤ ψ y`. -/
structure AntitoneGaloisConnection {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (φ : P → Q) (ψ : Q → P) : Prop where
  gc : ∀ (x : P) (y : Q), y ≤ φ x ↔ x ≤ ψ y

/-- **Definition 16 and Proposition 5**:
    (1) `x ≤ ψ (φ x)` and `y ≤ φ (ψ y)`
    (2) `φ` and `ψ` are antitone
    (3) `φ (ψ (φ x)) = φ x` and `ψ (φ (ψ y)) = ψ y` -/
theorem AntitoneGaloisConnection.le_ψ_φ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {φ : P → Q} {ψ : Q → P} (h : AntitoneGaloisConnection φ ψ) (x : P) :
    x ≤ ψ (φ x) := by
  sorry

theorem AntitoneGaloisConnection.le_φ_ψ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {φ : P → Q} {ψ : Q → P} (h : AntitoneGaloisConnection φ ψ) (y : Q) :
    y ≤ φ (ψ y) := by
  sorry

theorem AntitoneGaloisConnection.antitone_φ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {φ : P → Q} {ψ : Q → P} (h : AntitoneGaloisConnection φ ψ) :
    Antitone φ := by
  sorry

theorem AntitoneGaloisConnection.φ_ψ_φ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {φ : P → Q} {ψ : Q → P} (h : AntitoneGaloisConnection φ ψ) (x : P) :
    φ (ψ (φ x)) = φ x := by
  sorry

/-- **§0.3 (Closure Operator)**: An extensive, monotone, idempotent map on `P`. -/
structure ClosureOperator (P : Type u) [PartialOrder P] where
  cl        : P → P
  extensive : ∀ x : P, x ≤ cl x
  monotone  : Monotone cl
  idemp     : ∀ x : P, cl (cl x) = cl x

namespace AntitoneGaloisConnection

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
variable {φ : P → Q} {ψ : Q → P}

theorem antitone_ψ (h : AntitoneGaloisConnection φ ψ) : Antitone ψ := by
  sorry

theorem ψ_φ_ψ (h : AntitoneGaloisConnection φ ψ) (y : Q) : ψ (φ (ψ y)) = ψ y := by
  sorry

theorem iff_antitone_extensive :
    AntitoneGaloisConnection φ ψ ↔ Antitone φ ∧ Antitone ψ ∧
      (∀ x, x ≤ ψ (φ x)) ∧ (∀ y, y ≤ φ (ψ y)) := by
  sorry

/-- Proposition 6. Each inverse image of a principal filter must be a principal ideal. -/
theorem exists_dualAdjoint_iff (f : P → Q) :
    (∃ g : Q → P, AntitoneGaloisConnection f g) ↔
      ∀ y, ∃ a : P, ∀ x, y ≤ f x ↔ x ≤ a := by
  sorry

theorem dualAdjoint_unique {χ : Q → P}
    (h : AntitoneGaloisConnection φ ψ) (k : AntitoneGaloisConnection φ χ) : ψ = χ := by
  sorry

/-- Proposition 7. Joins become meets, including the empty join. -/
theorem exists_dualAdjoint_iff_sends_joins_to_meets {L : Type u} {V : Type v}
    [CompleteLattice L] [CompleteLattice V] (f : L → V) :
    (∃ g : V → L, AntitoneGaloisConnection f g) ↔
      ∀ S : Set L, f (CompleteLattice.sSup S) = CompleteLattice.sInf (image f S) := by
  sorry

/-- Proposition 8. The two composites act as closure operators. -/
def leftClosure (h : AntitoneGaloisConnection φ ψ) : ClosureOperator P where
  cl x := ψ (φ x)
  extensive := h.le_ψ_φ
  monotone := by sorry
  idemp := by sorry

def rightClosure (h : AntitoneGaloisConnection φ ψ) : ClosureOperator Q where
  cl y := φ (ψ y)
  extensive := h.le_φ_ψ
  monotone := by sorry
  idemp := by sorry

/-- On fixed points the two order reversals are inverse. -/
theorem duality_on_fixed_points (h : AntitoneGaloisConnection φ ψ) :
    (∀ x, h.leftClosure.cl x = x → h.rightClosure.cl (φ x) = φ x ∧ ψ (φ x) = x) ∧
    (∀ y, h.rightClosure.cl y = y → h.leftClosure.cl (ψ y) = ψ y ∧ φ (ψ y) = y) := by
  sorry

end AntitoneGaloisConnection

namespace Relation

variable {P : Type u} {Q : Type v}

/-- Definition 17. Common right and left neighbours of a set. -/
def commonRight (R : Relation P Q) (A : Set P) : Set Q :=
  {y | ∀ x ∈ A, (x, y) ∈ R}

def commonLeft (R : Relation P Q) (B : Set Q) : Set P :=
  {x | ∀ y ∈ B, (x, y) ∈ R}

theorem commonNeighbours_galois (R : Relation P Q) :
    AntitoneGaloisConnection R.commonRight R.commonLeft := by
  sorry

/-- Theorem 2. Recover the inducing relation uniquely from singleton images. -/
theorem exists_unique_of_galois {f : (A : Set P) → Set Q} {g : (B : Set Q) → Set P}
    (h : AntitoneGaloisConnection f g) :
    ∃ R : Relation P Q, R = {p | p.2 ∈ f {p.1}} ∧ R = {p | p.1 ∈ g {p.2}} ∧
      R.commonRight = f ∧ R.commonLeft = g ∧
      ∀ T : Relation P Q, T.commonRight = f → T.commonLeft = g → T = R := by
  sorry

end Relation

namespace CompleteLattice

/-- Proposition 9. The lower adjoint is determined by the upper adjoint,
and conversely. The lower adjoint preserves all joins. -/
theorem adjoint_of_preserves_infima {L : Type u} {V : Type v}
    [CompleteLattice L] [CompleteLattice V] (f : V → L)
    (hf : PreservesInfima f) :
    ∃ g : L → V, (∀ x y, x ≤ f y ↔ g x ≤ y) ∧
      PreservesSuprema g ∧
      (∀ x, g x = sInf {y | x ≤ f y}) ∧ (∀ y, f y = sSup {x | g x ≤ y}) ∧
      ((∀ x y, g x = g y → x = y) ↔ ∀ x, ∃ y, f y = x) ∧
      ((∀ x y, f x = f y → x = y) ↔ ∀ y, ∃ x, g x = y) := by
  sorry

end CompleteLattice

end Aim
