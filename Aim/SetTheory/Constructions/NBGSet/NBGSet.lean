/-!
# The NBG set

Scaffold for the axiomatic construction of sets by the von Neumann–Bernays–Gödel
axioms. It has no declarations yet. The primitives, the axioms and the
theorems of NBG go here when that development starts (SET-002).

In NBG the objects are classes. A set is a class that is a member of some
class, and a proper class is a class that is a member of none.

This construction sits beside the typed set and never replaces `Aim.Set`.
Other subjects import `Aim/SetTheory/`, never this file.

The certificate against the set contract is in `Satisfies/SetInterface.lean`.
The design is in `architecture/set-interfaces.md`.
-/

namespace Aim

end Aim
