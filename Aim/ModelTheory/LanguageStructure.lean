/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetaLanguage.Set
import Aim.MetaLanguage.Collections.Tuple

/-!
# Languages and structures

Source: David Marker, *Model Theory: An Introduction* (Springer, 2002),
§1.1 "Languages and Structures", Definitions 1.1.1 and 1.1.2, p. 8.

A language names the symbols: function symbols, relation symbols and
constant symbols, with a number of places for each function symbol and each
relation symbol. A structure for a language gives a nonempty universe and
says what each symbol stands for in it.

| The book | Here |
| --- | --- |
| a language `L` | `L : Language` |
| the sets `F`, `R`, `C` of symbols | `L.FunctionSymbol`, `L.RelationSymbol`, `L.ConstantSymbol` |
| the positive integers `n_f`, `n_R` | `L.functionArity f`, `L.relationArity r` |
| an `L`-structure | a term of `L.Structure` |
| the universe `M` | `Universe` |
| `Mⁿ` | `MetaTuple Universe n` |
| `f^M : M^{n_f} → M` | `functionInterpretation f` |
| `R^M ⊆ M^{n_R}` | `relationInterpretation r` |
| `c^M ∈ M` | `constantInterpretation c` |

The book writes a relation symbol as `R`. A symbol is an element of the set
of relation symbols, so it is the lowercase `r` here.

The sets of the book are types here, and a subset of `Mⁿ` is a `MetaSet` of
tuples, as everywhere in the logic layers.

## Equality

A language has no equality symbol unless one is put among its relation
symbols. The book does otherwise: when it comes to formulas it gives every
language "the equality symbol =" (p. 9), read as identity in every
structure. Here first-order logic is defined without `=`, and first-order
logic with equality is that logic with the symbol and its axioms added.
From there on the two agree.
-/

namespace Aim

universe u v

/-- A language (Marker, Definition 1.1.1): function symbols, relation symbols
and constant symbols, with a positive number of places for each function
symbol and each relation symbol. Any of the three types of symbols may be
empty. -/
structure Language : Type (u + 1) where
  /-- The function symbols. -/
  FunctionSymbol : Type u
  /-- The relation symbols. -/
  RelationSymbol : Type u
  /-- The constant symbols. -/
  ConstantSymbol : Type u
  /-- The function symbol `f` is a function of `functionArity f` variables. -/
  functionArity : FunctionSymbol → Nat
  /-- The relation symbol `r` is a relation of `relationArity r` places. -/
  relationArity : RelationSymbol → Nat
  /-- A function symbol has at least one variable. -/
  functionArity_pos : ∀ f : FunctionSymbol, 0 < functionArity f
  /-- A relation symbol has at least one place. -/
  relationArity_pos : ∀ r : RelationSymbol, 0 < relationArity r

/-- A structure for the language `L` (Marker, Definition 1.1.2): a nonempty
universe, a function on it for each function symbol, a set of tuples for each
relation symbol, and an element for each constant symbol. -/
structure Language.Structure (L : Language.{u}) : Type (max u (v + 1)) where
  /-- The universe, also called the domain or the underlying set. -/
  Universe : Type v
  /-- The universe is nonempty. -/
  universe_nonempty : Nonempty Universe
  /-- The interpretation of a function symbol: a function of as many
  variables as the symbol has. -/
  functionInterpretation (f : L.FunctionSymbol) :
    MetaTuple Universe (L.functionArity f) → Universe
  /-- The interpretation of a relation symbol: a set of tuples, each as long
  as the symbol has places. -/
  relationInterpretation (r : L.RelationSymbol) :
    MetaSet (MetaTuple Universe (L.relationArity r))
  /-- The interpretation of a constant symbol: an element of the universe. -/
  constantInterpretation : L.ConstantSymbol → Universe

end Aim
