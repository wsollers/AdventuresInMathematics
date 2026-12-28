/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Arithmetic.Addition.Properties
import Aim.Algebra.Arithmetic.Multiplication.Properties
import Aim.Algebra.Operations.Theorems.Properties
import Aim.Algebra.Elements.Theorems.IdentityElement
import Aim.Algebra.Elements.Theorems.AbsorbingElement

/-!
# Theorems about two operations

The laws of one operation, and the theorems proved once from them, are in
`Aim/Algebra/Operations/` and `Aim/Algebra/Elements/`. The theorems that say
a class of `+` or of `*` is a general law are in
`Aim/Algebra/Arithmetic/Addition/Properties.lean` and
`Aim/Algebra/Arithmetic/Multiplication/Properties.lean`. This file imports
both and has what needs two operations.

**Proved once.** `LeftDistributiveOver.distributiveOver_of_commutative`: for
a commutative `mul`, distributing from the left gives distributing from the
right.

**Each class says a general law.**

| Class | General law |
|---|---|
| `IsMulAdd X` | `(multiplication X).LeftDistributiveOver (addition X)` |
| `IsAddMul X` | `(multiplication X).RightDistributiveOver (addition X)` |
| `IsDistrib X` | `(multiplication X).DistributiveOver (addition X)` |

Every proof in this file is written.

Throughout, `X` is a type, `mul` and `add` are binary operations on `X`, and
`a`, `b` and `c` are elements of `X`.
-/

namespace Aim

universe u

namespace BinaryOperation

-- ## Distributivity

/-- For a commutative `mul`, distributing over `add` from the left gives
distributing from the right as well. -/
theorem LeftDistributiveOver.distributiveOver_of_commutative {X : Type u}
    {mul add : BinaryOperation X}
    (hl : mul.LeftDistributiveOver add) (hc : mul.Commutative) :
    mul.DistributiveOver add := by
    constructor
    . exact hl
    .
        intro a b c
        rw [hc (add a b) c, hc a c, hc b c]
        exact hl c a b

end BinaryOperation

-- ## Addition and multiplication together

/-- The class `IsMulAdd` says that multiplication distributes over addition
from the left. -/
theorem isMulAdd_iff {X : Type u} [Add X] [Mul X] :
    IsMulAdd X ↔
        (multiplication X).LeftDistributiveOver (addition X) := by
    constructor
    .
        intro h
        exact h.mul_add
    .
        intro h
        exact ⟨h⟩

/-- The class `IsAddMul` says that multiplication distributes over addition
from the right. -/
theorem isAddMul_iff {X : Type u} [Add X] [Mul X] :
    IsAddMul X ↔
        (multiplication X).RightDistributiveOver (addition X) := by
    constructor
    .
        intro h
        exact h.add_mul
    .
        intro h
        exact ⟨h⟩

/-- The class `IsDistrib` says that multiplication distributes over
addition, from the left and from the right. -/
theorem isDistrib_iff {X : Type u} [Add X] [Mul X] :
    IsDistrib X ↔
        (multiplication X).DistributiveOver (addition X) := by
    constructor
    .
        intro h
        exact ⟨h.mul_add, h.add_mul⟩
    .
        intro h
        exact { mul_add := h.1, add_mul := h.2 }

end Aim
