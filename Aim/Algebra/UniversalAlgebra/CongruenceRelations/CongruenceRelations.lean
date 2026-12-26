/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/

/-!
# Congruence Relations

Placeholder for congruence relations. This file has no declarations and no
imports yet. What goes here is to be written in by the user.

The file was made on 18 December 2026 as `Aim/Relations/Congruence/` and
moved here the same day at the user's word.

For one binary law, an equivalence relation compatible with it is
`op.CompatibleWith R`, in `Aim/Algebra/Operations/Interface/QuotientLaw.lean`
(Bourbaki). No definition of a congruence for a general algebra is written,
and no source for one has been chosen. `architecture/identity-and-equality.md`, under "Open:
equivalence and congruence", records that the user intends equivalence and
congruence to be stated, and leaves open whether they are also stated for a
bare relation `X → X → Prop`.

What the first declaration will need:

* an operation. The operation types, `BinaryOperation` among them, are in
  `Aim/Algebra/Operations/Interface/BinaryOperation.lean`;
* an equivalence relation. `Relation.IsEquivalenceOn` is the predicate, and
  `Aim/Relations/Equivalence` holds the classes and the canonical mapping.
-/

namespace Aim

end Aim
