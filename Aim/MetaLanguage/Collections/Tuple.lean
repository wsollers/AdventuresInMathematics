/-!
# Metalanguage tuples

A tuple of length `k` over `X` gives one element of `X` for each of the
positions `0, …, k - 1`. Its length is part of its type, which is what
separates it from a list: a symbol of arity `k` takes a tuple of length `k`
as its arguments.

This uses Lean's `Fin` directly. It is a tool for syntax, not a construction
of mathematical tuples or products.
-/

namespace Aim

universe u

/-- A tuple of `k` elements of `X`. -/
abbrev MetaTuple (X : Type u) (k : Nat) : Type u :=
  Fin k → X

end Aim
