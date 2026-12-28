/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Addition.Addition
import Aim.Algebra.Laws.Operation
import Aim.Algebra.Structures.Magma
import Aim.Algebra.Operations.Theorems.Properties
import Aim.Algebra.Elements.Theorems.IdentityElement

/-!
# Properties of addition

`addition X` is the binary operation supplied by `Add X`: it sends `a`
and `b` to `a + b`. These statements relate the additive law classes and
the ordinary equations for `+` to the properties of that operation.
The left and right forms can be used independently.
-/

namespace Aim

universe u

-- ## Addition

/-- The class `IsAddAssoc` says that addition is associative. -/
theorem isAddAssoc_iff {X : Type u} [Add X] :
    IsAddAssoc X ↔ (addition X).Associative := by
    constructor
    .
        intro h
        exact h.add_assoc
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddComm` says that addition is commutative. -/
theorem isAddComm_iff {X : Type u} [Add X] :
    IsAddComm X ↔ (addition X).Commutative := by
    constructor
    .
        intro h
        exact h.add_comm
    .
        intro h
        exact ⟨h⟩

/-- The class `IsZeroAdd` says that `0` is a left identity of addition. -/
theorem isZeroAdd_iff {X : Type u} [Zero X] [Add X] :
    IsZeroAdd X ↔ (addition X).IsLeftIdentity 0 := by
    constructor
    .
        intro h
        exact h.zero_add
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddZero` says that `0` is a right identity of addition. -/
theorem isAddZero_iff {X : Type u} [Zero X] [Add X] :
    IsAddZero X ↔ (addition X).IsRightIdentity 0 := by
    constructor
    .
        intro h
        exact h.add_zero
    .
        intro h
        exact ⟨h⟩

/-- `0` is the identity of addition exactly when both zero laws hold. -/
theorem isIdentity_zero_iff {X : Type u} [Zero X] [Add X] :
    (addition X).IsIdentity 0 ↔ IsZeroAdd X ∧ IsAddZero X := by
    constructor
    .
        intro h
        exact ⟨⟨h.1⟩, ⟨h.2⟩⟩
    .
        intro h
        exact ⟨h.1.zero_add, h.2.add_zero⟩

/-- The class `IsAddIdentity` says that `0` is an identity of addition. It
is the law `IsIdentity` of any operation, said of `+`. -/
theorem isAddIdentity_iff {X : Type u} [Zero X] [Add X] :
    IsAddIdentity X ↔ (addition X).IsIdentity 0 := by
    constructor
    .
        intro h
        exact ⟨h.zero_add, h.add_zero⟩
    .
        intro h
        exact { zero_add := h.1, add_zero := h.2 }

/-- In a unital magma the additive identity is unique: any identity of
addition is `0`. -/
theorem eq_zero_of_isIdentity {X : Type u} [AddUnitalMagma X] {e : X}
    (he : (addition X).IsIdentity e) : e = 0 := by
    have hzero : (addition X).IsIdentity 0 :=
        isIdentity_zero_iff.mpr ⟨inferInstance, inferInstance⟩
    exact he.unique hzero

-- ## Cancellation

/-- Left cancellation for addition is left cancellation for its binary operation. -/
theorem isAddLeftCancel_iff {X : Type u} [Add X] :
    IsAddLeftCancel X ↔ (addition X).LeftCancellative := by
    sorry

/-- Right cancellation for addition is right cancellation for its binary operation. -/
theorem isAddRightCancel_iff {X : Type u} [Add X] :
    IsAddRightCancel X ↔ (addition X).RightCancellative := by
    sorry

/-- Two-sided cancellation for addition makes its binary operation cancellative. -/
theorem isAddCancellable_iff {X : Type u} [Add X] :
    IsCancellable X ↔ (addition X).Cancellative := by
    sorry

/-- The class `IsCancellable X` says that every element of `X` is cancellable
under addition. `isAddCancellable_iff` says the same of the whole operation. -/
theorem isCancellable_iff {X : Type u} [Add X] :
    IsCancellable X ↔ ∀ a : X, (addition X).IsCancellable a := by
    sorry

-- ## Negation as inversion

/-- The left inverse law says that negation gives a left inverse under addition. -/
theorem isNegAddCancel_iff {X : Type u} [Add X] [Zero X] [Neg X] :
    IsNegAddCancel X ↔ (addition X).IsLeftInverseOperation 0 (fun a => -a) := by
    sorry

/-- The right inverse law says that negation gives a right inverse under addition. -/
theorem isAddNegCancel_iff {X : Type u} [Add X] [Zero X] [Neg X] :
    IsAddNegCancel X ↔ (addition X).IsRightInverseOperation 0 (fun a => -a) := by
    sorry

/-- The additive inverse laws say that negation gives a two-sided inverse. -/
theorem isAddInverse_iff {X : Type u} [Add X] [Zero X] [Neg X] :
    IsAddInverse X ↔ (addition X).IsInverseOperation 0 (fun a => -a) := by
    sorry

-- ## Absorption and idempotence

/-- Adding any element to the right of a left absorbing element returns it. -/
theorem add_isLeftAbsorbing_iff {X : Type u} [Add X] (z : X) :
    (addition X).IsLeftAbsorbing z ↔ ∀ a : X, z + a = z := by
    sorry

/-- Adding any element to the left of a right absorbing element returns it. -/
theorem add_isRightAbsorbing_iff {X : Type u} [Add X] (z : X) :
    (addition X).IsRightAbsorbing z ↔ ∀ a : X, a + z = z := by
    sorry

/-- A two-sided absorbing element for addition satisfies both absorption laws. -/
theorem add_isAbsorbing_iff {X : Type u} [Add X] (z : X) :
    (addition X).IsAbsorbing z ↔ (∀ a : X, z + a = z) ∧ (∀ a : X, a + z = z) := by
    sorry

/-- Adding an idempotent element to itself returns the element. -/
theorem add_isIdempotent_iff {X : Type u} [Add X] (a : X) :
    (addition X).IsIdempotent a ↔ a + a = a := by
    sorry

end Aim
