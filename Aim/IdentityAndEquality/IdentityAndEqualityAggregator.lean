import Aim.IdentityAndEquality.Interface.Identity
import Aim.IdentityAndEquality.Interface.NumericalQuantifiers
import Aim.IdentityAndEquality.Theorems.Identity
import Aim.IdentityAndEquality.Theorems.NumericalQuantifiers
import Aim.IdentityAndEquality.Constructions.InductiveEquality.Satisfies.Identity
import Aim.IdentityAndEquality.Constructions.LeibnizEquality.Satisfies.Identity
import Aim.IdentityAndEquality.Constructions.LeanEquality.Satisfies.Identity

/-!
# Identity and Equality

The mathematics-facing development of identity and equality. Exports the
identity interface, its derived theorem vocabulary, Tarski's initial
numerical quantifiers, and the three constructions with their certificates:
Lean's `=`, `InductiveEq` and `LeibnizEq`.

The layout and rules are in `architecture/identity-and-equality.md`.
-/
