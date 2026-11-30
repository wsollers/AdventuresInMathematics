import Aim.MetaLanguage.Collections.List

/-!
# Text algorithms

Home for operations on strings of symbols. A string is a `MetaList` of
symbols, and the operations treat it as text:

* append: join two strings end to end;
* cut: take a prefix, drop a prefix, split at a position;
* replace: put one string in place of each occurrence of another;
* substitute: put a string in place of each occurrence of one symbol.

These know nothing about the grammar of a language. Substitution that must
respect binders and free variables belongs with the language whose binding
rules it implements.

This file has no declarations yet. An operation is added when a proof first
needs it.
-/

namespace Aim

end Aim
