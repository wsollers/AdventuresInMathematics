import Aim.MetaLanguage.Collections.List

/-!
# Text algorithms

Home for operations on strings of symbols. A string, or text, is a
`MetaList` of symbols, and the operations treat it as text:

* append: join two texts end to end;
* cut: take a prefix, drop a prefix, split at a position, cut a given text
  off the front;
* replace: put one text in place of each occurrence of another;
* substitute: put a text in place of each occurrence of one symbol.

These know nothing about the grammar of a language. Substitution that must
respect binders and free variables belongs with the language whose binding
rules it implements.

## What is here

| Operation | Name | Whose |
|---|---|---|
| append | `xs ++ ys` | Lean's |
| take a prefix, drop a prefix, split | `xs.take k`, `xs.drop k`, `xs.splitAt k` | Lean's |
| `ys` begins `xs`, ends `xs`, is part of `xs` | `ys <+: xs`, `ys <:+ xs`, `ys <:+: xs` | Lean's |
| cut the text `ys` off the front of `xs` | `MetaList.cutPrefix? xs ys` | this file |
| put `ys` in place of each symbol `a` in `xs` | `MetaList.substitute xs a ys` | this file |

Replacing one text by another is not written: nothing needs it yet. An
operation is added when a proof first needs it. The first consumer of this
file is `Aim/MetaLanguage/Nat.lean`, where a number is a text of strokes:
multiplication is `substitute` and subtraction is `cutPrefix?`.

A list written with brackets, such as `[]` or `x :: xs`, has the type
`List X`, and Lean does not look for `xs.substitute` there. So the
statements below write `substitute xs a ys`, never `xs.substitute a ys`.

Every theorem here is a learner exercise. Each was proved in a scratch file
on 6 December 2026, so each is provable as stated.
-/

namespace Aim

universe u

namespace MetaList

-- ## Cutting

/-- Cut the text `ys` off the front of `xs`. The answer is the rest of `xs`,
or `none` when `xs` does not begin with `ys`. -/
def cutPrefix? {X : Type u} [DecidableEq X] : MetaList X → MetaList X → Option (MetaList X)
  | xs, [] => some xs
  | [], _ :: _ => none
  | x :: xs, y :: ys => if x = y then cutPrefix? xs ys else none

/-- Cutting off the empty text leaves the text as it is. -/
theorem cutPrefix?_nil {X : Type u} [DecidableEq X]
    (xs : MetaList X) :
    cutPrefix? xs [] = some xs := by
  sorry

/-- Cutting `ys` off the front of `xs` leaves `zs` exactly when `xs` is `ys`
followed by `zs`. -/
theorem cutPrefix?_eq_some_iff {X : Type u} [DecidableEq X]
    (xs ys zs : MetaList X) :
    cutPrefix? xs ys = some zs ↔ xs = ys ++ zs := by
  sorry

/-- The cut succeeds exactly when `ys` begins `xs`. -/
theorem isSome_cutPrefix?_iff {X : Type u} [DecidableEq X]
    (xs ys : MetaList X) :
    (cutPrefix? xs ys).isSome ↔ ys <+: xs := by
  sorry

-- ## Substituting

/-- Put the text `ys` in place of each occurrence of the symbol `a` in `xs`.
Every other symbol of `xs` is kept. -/
def substitute {X : Type u} [DecidableEq X] (xs : MetaList X) (a : X) (ys : MetaList X) :
    MetaList X :=
  match xs with
  | [] => []
  | x :: xs => (if x = a then ys else [x]) ++ substitute xs a ys

/-- The empty text has no symbol to replace. -/
theorem substitute_nil {X : Type u} [DecidableEq X]
    (a : X) (ys : MetaList X) :
    substitute [] a ys = [] := by
  sorry

/-- The first symbol is replaced when it is `a` and kept otherwise; the
rest of the text is treated in the same way. -/
theorem substitute_cons {X : Type u} [DecidableEq X]
    (x : X) (xs : MetaList X) (a : X) (ys : MetaList X) :
    substitute (x :: xs) a ys = (if x = a then ys else [x]) ++ substitute xs a ys := by
  sorry

/-- Substituting in two texts joined end to end is substituting in each. -/
theorem substitute_append {X : Type u} [DecidableEq X]
    (xs zs : MetaList X) (a : X) (ys : MetaList X) :
    substitute (xs ++ zs) a ys = substitute xs a ys ++ substitute zs a ys := by
  sorry

/-- The text that is the one symbol `a` becomes `ys`. -/
theorem substitute_singleton {X : Type u} [DecidableEq X]
    (a : X) (ys : MetaList X) :
    substitute [a] a ys = ys := by
  sorry

end MetaList
end Aim
