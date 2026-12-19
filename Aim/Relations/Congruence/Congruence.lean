/-!
# Congruence Relations

Placeholder for congruence relations. This file has no declarations and no
imports yet. What goes here is to be written in by the user.

No definition of a congruence is written in the project, and no source for
one has been chosen. `architecture/identity-and-equality.md`, under "Open:
equivalence and congruence", records that the user intends equivalence and
congruence to be stated, and leaves open whether they are also stated for a
bare relation `X → X → Prop`.

Two things to settle before the first declaration:

* equivalence relations come first, and `Aim/Relations/Equivalence` holds no
  declaration yet;
* the operation types are in `Aim/Algebra/Laws/Operation.lean`, and an
  operation read as a relation is in `Aim/Functions/Interface/Operation.lean`.
  `architecture/relations-functions-maps.md` says that relations do not
  import functions, so which of these this folder may import is not decided.
-/

namespace Aim

end Aim
