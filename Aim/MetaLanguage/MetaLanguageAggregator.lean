/-
Copyright (c) 2026 William Sollers. All rights reserved.
-/
import Aim.MetaLanguage.Set
import Aim.MetaLanguage.Collections.CollectionsAggregator
import Aim.MetaLanguage.Algorithms.AlgorithmsAggregator
import Aim.MetaLanguage.Nat

/-!
# The metalanguage

The metalanguage of mathematics: the tools used to build logic. It holds the
data structures that a formal language is written with, and nothing else.
Only the logic layers import it.

In the notes, the **object language** is the formal language under study
(symbols, expressions, formulas), and the **metalanguage** is the language
used to describe it. Enderton fixes his metalanguage in Chapter 0, "Useful
Facts about Sets". This module is the Lean counterpart of Chapter 0:
everything here is assumed machinery, not a construction under study.

## Contents

| Tool | Name | File | What it is |
|---|---|---|---|
| Identity | `=` | none | Lean's `=`, used directly |
| Set | `MetaSet X` | `Set.lean` | today the typed set `Set X` |
| Tuple | `MetaTuple X k` | `Collections/Tuple.lean` | `Fin k → X` |
| List | `MetaList X` | `Collections/List.lean` | Lean's `List X` |
| Multiset | `MetaMultiset X` | `Collections/Multiset.lean` | lists up to permutation |
| Tree | `MetaTree X` | `Collections/Tree.lean` | a host inductive type |
| Text algorithms | `MetaList.cutPrefix?`, `MetaList.substitute` | `Algorithms/Text.lean` | cut a text off the front of another; put a text in place of each occurrence of a symbol |
| Natural number | `MetaNat` | `Nat.lean` | a text of strokes, `MetaList Stroke`; arithmetic by the text algorithms |

Every type here carries the prefix `Meta`, except `Stroke`, the one symbol a
`MetaNat` is written with. A logic file that needs a set, a tuple, a list, a
multiset or a tree uses the `Meta` name.

Arities, variable indices and lengths are Lean's `Nat`, used directly:
`MetaTuple X k` takes `k : Nat`. `MetaNat` (added 6 December 2026) is a
natural number written as text, with `toNat` and `ofNat` to and from
Lean's `Nat`. Nothing uses it in place of `Nat` yet; whether logic's
bookkeeping moves to it is not decided.

Identity is Lean's `=`, used directly. On a type of formulas it is syntactic
identity: two formulas are equal exactly when they are the same formula.
`Aim/IdentityAndEquality` is the mathematics-facing development of identity,
equality, and later equivalence and congruence; this module does not import
it. Equality of value (two formulas with the same truth value) is a
definition of the logic layer, not a tool of the metalanguage.

An item is added when a proof first needs it.

## The two-tier rule

| | Metalanguage (this module) | Object-level build-out |
|---|---|---|
| Where | `Logic`, `ProofTheory`, `ModelTheory` only | `Set`, `Number`, `Algebra`, `Topology`, `Analysis` |
| ℕ | Lean's `Nat`; `MetaNat` as text | Peano axioms + one construction, nothing skipped |
| Sequences | Lean's `List` | whatever the object theory builds |
| Sets | `MetaSet`, borrowed from the typed set | set theory: axioms + one development |
| `=` | Lean's `Eq` | the `=` symbol of first-order logic, with its axioms |
| Automation | anything, e.g. `omega`, `simp`, `decide` | only what the construction has earned |

In the metalanguage we **lean on Lean**: built-in types and their library
lemmas are tools, as Enderton's Chapter 0 is a toolkit. Rebuilding them here
would teach nothing that the object-level build-out does not teach properly.

In the object-level build-out, axioms are the **fields of a `structure`**
(e.g. a `PeanoSystem`), never Lean `axiom` declarations, so Lean's trusted base
never grows; one implementation is then proved to satisfy them.

## The one borrowed tool

`MetaSet` is the typed set from `Aim/SetTheory`. This is the only thing the
metalanguage takes from an object-level layer. It is safe while the set files
it imports depend on nothing outside `Aim/SetTheory`. `Set.lean` states the
trigger for replacing it with a set of the metalanguage's own.

## Import rule

* `Aim.Logic`, `Aim.ProofTheory`, `Aim.ModelTheory`, `Aim.TypeTheory`, and
  `Aim.LambdaCalculus` (and the root aggregator `Aim`) may import these tools.
* This module imports Lean's core library and the set files named in
  `Set.lean`. It imports nothing else from the project.
* General `Aim.Induction` proofs depend on the shared set interface, not on
  this module.
* The object-level layers must not import it, and must not use `Nat`, `List`
  or a library `Set`, except in one **bridge file** per subject, which proves
  the construction agrees with the built-in (e.g. Peano ℕ ≅ `Nat`).

This keeps the object-level build-out buildable from its own axioms alone.

## Trusted host

Lean's kernel and core logic: `Prop`, `=`, `∧`, `∨`, `¬`, `→`, `↔`, `∀`, `∃`,
`True`, `False`, and the inductive-type mechanism. Classical excluded middle
and choice are allowed when stated.
-/
