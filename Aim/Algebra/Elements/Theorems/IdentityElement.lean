/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Elements.Interface.IdentityElement
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about identity elements

A law has at most one identity (Bourbaki, *Algebra I*, I, §2, no. 1, p. 12).
This is why one may say "the" identity. Every proof in this file is written.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- A left identity and a right identity of one operation are equal.

`op e f` is `f` because `e` is a left identity, and it is `e` because `f`
is a right identity. -/
theorem IsLeftIdentity.eq_of_isRightIdentity {X : Type u}
    {op : BinaryOperation X} {e f : X}
    (he : op.IsLeftIdentity e) (hf : op.IsRightIdentity f) : e = f := by
    have hleft : op e f = f := he f
    have hright : op e f = e := hf e
    rw [hright] at hleft
    exact hleft

/-- An operation has at most one identity. -/
theorem IsIdentity.unique {X : Type u} {op : BinaryOperation X} {e f : X}
    (he : op.IsIdentity e) (hf : op.IsIdentity f) : e = f := by
    exact IsLeftIdentity.eq_of_isRightIdentity he.1 hf.2

/-- For a commutative operation a left identity is an identity. -/
theorem IsLeftIdentity.isIdentity_of_commutative {X : Type u}
    {op : BinaryOperation X} {e : X}
    (he : op.IsLeftIdentity e) (hc : op.Commutative) : op.IsIdentity e := by
    constructor
    . exact he
    .
        intro a
        rw [hc a e]
        exact he a

end BinaryOperation

end Aim
