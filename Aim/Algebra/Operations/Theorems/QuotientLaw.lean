/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.Algebra.Operations.Interface.QuotientLaw
import Aim.Algebra.Operations.Interface.Properties

/-!
# Theorems about quotient laws

Bourbaki, *Algebra I*, I, §1, no. 6, p. 11.
-/

namespace Aim

universe u

namespace BinaryOperation

/-- The quotient law sends the classes of `a` and `b` to the class of
`op a b`. This is Bourbaki's definition of the quotient law, and it says
that the canonical mapping is a homomorphism. -/
theorem quotientLaw_canonicalMap {X : Type u} [SetModel X] [SetModel (Set X)]
    [SetModel (X × X)] {op : BinaryOperation X} {R : Relation X X}
    (R_equivalence : R.IsEquivalenceOn Set.univ) (op_compatible : op.CompatibleWith R)
    (a b : X) :
    op.quotientLaw R R_equivalence op_compatible (R.canonicalMap a) (R.canonicalMap b) =
        R.canonicalMap (op a b) := by
    sorry

/-- The quotient of an associative law is associative. -/
theorem Associative.quotientLaw {X : Type u} [SetModel X] [SetModel (Set X)]
    [SetModel (X × X)] {op : BinaryOperation X} (op_associative : op.Associative)
    {R : Relation X X} (R_equivalence : R.IsEquivalenceOn Set.univ)
    (op_compatible : op.CompatibleWith R) :
    (op.quotientLaw R R_equivalence op_compatible).Associative := by
    sorry

/-- The quotient of a commutative law is commutative. -/
theorem Commutative.quotientLaw {X : Type u} [SetModel X] [SetModel (Set X)]
    [SetModel (X × X)] {op : BinaryOperation X} (op_commutative : op.Commutative)
    {R : Relation X X} (R_equivalence : R.IsEquivalenceOn Set.univ)
    (op_compatible : op.CompatibleWith R) :
    (op.quotientLaw R R_equivalence op_compatible).Commutative := by
    sorry

end BinaryOperation

end Aim
