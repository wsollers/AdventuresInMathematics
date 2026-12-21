/-!
# The TG set

Scaffold for the axiomatic construction of sets by the Tarski–Grothendieck
axioms. It has no declarations yet. The primitives, the axioms and the
theorems of TG go here when that development starts (SET-002).

TG is Zermelo–Fraenkel set theory with Tarski's axiom: every set is a member
of a universe, a set that is closed under the operations of set theory. Every
object is a set, as in ZFC; there are no proper classes among the objects.

This construction sits beside the typed set and never replaces `Aim.Set`.
Other subjects import `Aim/SetTheory/`, never this file.

The certificate against the set contract is in `Satisfies/SetInterface.lean`.
The design is in `architecture/set-interfaces.md`.
-/

namespace Aim

end Aim
