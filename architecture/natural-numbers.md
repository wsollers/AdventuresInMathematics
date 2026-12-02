# Peano Systems and the Natural-Number Interface

A **Peano system** (`Aim.PeanoSystem`, in `Aim/PeanoSystem/`) is a type with a
base element and a successor map satisfying three axioms: the base is not a
successor, successor is injective, and induction. It does not say what the
base element is called. The source is Feferman, *The Number Systems*,
Chapter 3.

The **natural numbers** (`Aim.NaturalNumbers`) are a Peano system whose base
is written `0`. A one-based system, whose base is written `1`, can be added
later as a second marker class over the same Peano system.

Theorems that do not depend on the name of the base, in particular definition
by recursion, are stated against `PeanoSystem`. Arithmetic and order, whose
defining equations do depend on it, are stated against `NaturalNumbers`.

Each construction owns a `Satisfies` certificate. Lean's kernel `Nat` is the
first construction (`Aim.LeanNat`). Correspondence with Lean and Mathlib is
checked only by the separate `validation/mathlib` package.

## Scope

Required of the natural-number layer:

1. Recursion: the iteration theorem, `recurse`, and its two equations.
2. Addition: definition, defining equations, associative, commutative,
   identity, cancellation.
3. Order: `≤` and `<`, a total order, compatibility with successor and `+`.
4. The cast into a field, `natCast`, which lives with the Archimedean property.

The [plan](#plan) below orders this scope. It also brings in what the
earlier version of this file deferred: recursion whose step sees the index,
categoricity, strong induction with the least-element principle, the
one-based marker, and multiplication.

Still deferred until a consumer needs them: exponentiation, recursion on a
general well-founded relation, and the first-order theory of addition as an
object of logic, which belongs to LOGIC-001.

The [cardinality design](cardinality.md) is a consumer. Counting needs the
order of item 3 (stage 6). Countable sets need strong induction with the
least-element principle (stage 6), multiplication or another way to pair
two numbers (stage 8), and categoricity (stage 3), so that "countable" does
not depend on the system of natural numbers.

## Plan

Written 30 November 2026 and tracked as NAT-001 in the root `TODO.md`. It is
a plan, not authorization to write the Lean files, and its five decisions
are open. The definitions below and the statements marked *checked* were
typechecked in a scratch file; no Lean file was added.

### What Feferman does

Feferman's system is one-based throughout Chapter 3, "The Positive
Integers". Page numbers are the printed ones.

| Item | Page | Statement | In this project |
| --- | --- | --- | --- |
| 3.1 Definition | 65 | A Peano system `(P, Sc, 1)`: (i) `Sc x ≠ 1`; (ii) `Sc` is one-to-one; (iii) a subset containing `1` and closed under `Sc` is all of `P` | `PeanoSystem` with `base_not_succ`, `succ_injective`, `induction` (present) |
| 3.2 Axiom | 65 | There exists at least one Peano system | The certificate for `LeanNat`; its three fields are `sorry` |
| Three systems | 65–66 | Each satisfies two of the conditions and fails the third | Not written (stage 0) |
| 3.3 Theorem | 66 | Every element is `1` or the successor of a unique element | Not written (stage 1) |
| 3.4 Theorem | 68 | For a set `S`, an element `c` and a function `G` on `S`, there is a unique `F` with `F 1 = c` and `F (Sc x) = G (F x)` | `recursion` is stated and is `sorry`; uniqueness is a comment |
| 3.4′ Theorem | 70 | The same with `F (Sc x) = G (x, F x)` | Not written (stage 3) |
| 3.5 Theorem | 71 | Any two Peano systems are isomorphic | Not written (stage 3) |
| 3.6 Convention | 72 | Fix one Peano system and call it the positive integers | A marker class (stage 5) |
| Exercise 3.1.1 | 72 | `Sc x ≠ x` | Not written (stage 1) |
| 3.7, 3.7′ Theorems | 74–75 | Recursion with a parameter: `F (x, 1) = H x` and `F (x, Sc y) = G (x, F (x, y))` | No theorem is needed: apply 3.4 once for each `x` |
| 3.8 Definition | 75 | Addition: `x + 1 = Sc x` and `x + Sc y = Sc (x + y)` | Not written (stage 7) |
| 3.9 Theorem | 75 | Addition is associative | Not written (stages 6 and 7) |

§3.3, "Order", p. 82 onward, has not been read for this plan.

### The iteration data and the function

Theorem 3.4 has two parts. The **data** are a set `S`, an element `c` of it
and a function `G` from `S` to `S`. The **function** is the `F` that the
data determine. In Lean the data are a type `X`, a starting value `a : X`
and a step `f : X → X`, passed as plain arguments. One predicate names the
relation between the data and the function.

```lean
/-- `g` is the iteration of `f` from `a`. -/
def IsIteration {N : Type u} [PeanoSystem N] {X : Type v}
    (a : X) (f : X → X) (g : N → X) : Prop :=
  g PeanoSystem.base = a ∧ ∀ n : N, g (succ n) = f (g n)
```

Theorem 3.4 is then two statements: some `g` is the iteration of `f` from
`a`, and any two such are equal. The functions the later stages use are all
iterations.

| Function on `N` | Starting value | Step |
| --- | --- | --- |
| `recurse a f` | `a` | `f` |
| A homomorphism from `N` to a Peano system `M` | the base of `M` | the successor of `M` |
| The identity on `N` | the base of `N` | the successor of `N` |
| `fun n => m + n`, zero-based | `m` | `succ` |
| `fun n => m + n`, one-based | `succ m` | `succ` |
| `fun n => m * n`, zero-based | `0` | `(· + m)` |
| `fun n => m * n`, one-based | `m` | `(· + m)` |
| `natCast` | `0` | `(· + 1)` |

So the uniqueness of addition, of multiplication, of the cast and of the
isomorphism between two Peano systems are one theorem.

- *Checked:* uniqueness is proved by induction alone. It does not use the
  existence half.
- *Checked:* Theorem 3.5 follows from existence and uniqueness. The two
  homomorphisms compose to an iteration of the successor from the base, and
  so does the identity. Feferman's proof argues element by element and uses
  3.3; this one does not.
- The data are plain arguments and not a class, because one type carries
  many data: addition uses `(m, succ)` for every `m`.

Lean's own structural recursion (`match` on `Nat`) is not available on an
abstract `N`. It may be used only inside the `LeanNat` certificate.

### Is the Peano system well defined

Four checks, in this order.

1. **The statement matches 3.1.** The one difference is that condition
   (iii) is stated here for a predicate and by Feferman for a subset. Stage
   0 adds the set form as a lemma (*checked*).
2. **One exists.** Feferman assumes it as Axiom 3.2. Here it is a theorem:
   Lean's `Nat` is one. That theorem is the `LeanNat` certificate, and its
   three fields are `sorry`. Until they are proved, every theorem about
   `[PeanoSystem N]` is about a class with no proved instance.
3. **The three conditions are independent.** Three small types under
   `tests/`, each satisfying two conditions and failing the third, as on
   Feferman pp. 65–66.
4. **It is unique up to isomorphism.** Theorem 3.5, in stage 3.

### Stages

Each stage is definitions, then statements, then proofs. The next stage
starts when every statement it depends on is proved.

| Stage | Content | Needs |
| --- | --- | --- |
| 0. The definition is sound | The `LeanNat` certificate proved; induction in set form; the three non-examples | nothing |
| 1. Induction and the successor | 3.3 (`eq_base_or_succ`, with uniqueness); `succ n ≠ n`; a successor is not the base | induction |
| 2. Iteration | `IsIteration`; 3.4 existence (`recursion`) and uniqueness; `recurse` with its equations | induction; see decision 3 |
| 3. What iteration gives | 3.5 isomorphism; 3.4′ recursion whose step sees the index; a note that 3.7 needs no theorem | stage 2 |
| 4. Algebraic underpinnings | The one-sided laws and the bundles that stage 6 will certify (below) | nothing from stages 0–3 |
| 5. The two bases | `NaturalNumbers` (present) gains a `Zero` instance; a one-based marker with a `One` instance | stage 0 |
| 6. Additive arithmetic | The equations of `+`; uniqueness; existence; associativity, commutativity, cancellation; `≤` and `<` from `+`; a total order; strong induction and the least-element principle | stages 2, 4, 5 |
| 7. One-based arithmetic | Feferman 3.8 and its laws, related to stage 6 (decision 4) | stage 6 |
| 8. Multiplication | The equations of `*`; uniqueness; existence; distributivity, associativity, commutativity; a commutative semiring | stage 6 |

Notes on the order.

- Stage 1 is the first practice in induction. Nothing in stages 2 and 3
  depends on it if 3.5 is proved from uniqueness.
- *Checked:* 3.4′ follows from 3.4 by iterating on pairs `N × X` and
  proving by induction that the first component is the index.
- Stage 4 has no dependence on stages 0 to 3, so it can be done at any
  point before stage 6.
- The laws in stage 6 are proved from the equations and induction, so they
  do not wait for the proof of `recursion` (*checked* for `0 + n = n`). Only
  the existence statement does.
- Stage 6 is the structure that Presburger arithmetic describes. The name
  belongs to the first-order theory of that structure, which is a subject
  for LOGIC-001 and is not in this plan.

### Algebraic underpinnings (stage 4)

The laws that `Aim/Algebra/Laws/Operation.lean` lacks and stage 6 needs:

| Law | Statement | Why now |
| --- | --- | --- |
| right identity for `+` | `a + 0 = a` | It is one of the two equations that define zero-based addition. The file has only the left law `IsZeroAdd` |
| right identity for `*` | `a * 1 = a` | The same for one-based multiplication |
| right absorbing element | `a * 0 = 0` | One of the two equations that define zero-based multiplication; a theorem in a ring, an axiom in a semiring |
| cancellation | `a + b = a + c → b = c`, and on the right | A theorem of stage 6; the integers are built on it |

The bundles, built from the laws under `Aim/Algebra/Structures/`: semigroup,
monoid, commutative monoid, and later commutative semiring. The zero-based
system under `+` is a commutative monoid with cancellation. The one-based
system under `+` is a commutative semigroup with cancellation and has no
identity, so the two bases separate semigroup from monoid.

This is track A of [relations-functions-maps.md](relations-functions-maps.md#operations),
restricted to what stage 6 uses. The general statement of each law for an
arbitrary operation is designed there.

### The base and addition

The successor equation of addition does not mention the base and is stated
on `PeanoSystem`.

```lean
class IsAddSucc (N : Type u) [PeanoSystem N] [Add N] : Prop where
  add_succ : ∀ m n : N, m + succ n = succ (m + n)
```

The other equation is where the two bases differ.

| | Base equation | Is a general law |
| --- | --- | --- |
| Zero-based | `m + 0 = m` | yes: right identity |
| One-based | `m + 1 = succ m` | no |

Nothing about `+` can be proved from `add_succ` alone, because every
induction needs the base case. So the base must be chosen before additive
arithmetic, not after it.

A construction supplies `+` and proves the equations, as AGENTS.md requires.
*Checked:* `LeanNat` with `Nat.add` proves both zero-based equations by
`rfl`.

*Checked:* `NaturalNumbers` supplies the numeral `0` through `OfNat` only.
The general laws are stated with `[Zero X]`, so stage 5 adds a `Zero`
instance; the two zeros agree by `rfl`.

### Open decisions

Each has a recommendation. None is settled.

1. **Where the choice of base sits.** Recommended: `IsAddSucc` on
   `PeanoSystem`, the base equation on the marker, the laws proved for the
   zero-based system first (stage 6), and the one-based system derived from
   it (stage 7). Alternative: prove each law twice, once for each base.
2. **How the iteration data are abstracted.** Recommended: the predicate
   `IsIteration a f g` with plain arguments. Alternative: a structure for
   a type with an element and a function to itself, with homomorphisms
   between such structures; `PeanoSystem` would extend it. It reads closer
   to Feferman's "system" and costs a bundle for each use.
3. **What the proof of 3.4 is written with.** Recommended: a two-place
   predicate `N → X → Prop` for Feferman's relation `W`, so the proof does
   not wait for `Aim/Relations`. Alternative: wait for stages 0 to 2 of
   SET-001 and use `Relation` and `IsFunctionGraph`; the last step of the
   proof is then the bridge from a function graph to a function.
   *Revised 1 December 2026:* `Aim/Relations` now exists, and the route in
   IND-001 (root `TODO.md`) takes the alternative: the relation is the set
   of pairs generated by one step, in the sense of
   `Aim/Induction/GeneratedSet.lean`, and Feferman's (6) and (8) are cases
   of its inversion theorem. Not settled.
4. **What the one-based system is.** Two true statements; one should be the
   official relation.
   - The shift: on one Peano system with zero-based `+`, the operation
     `succ (m + n)` satisfies the one-based equations (*checked*).
   - The positive part: the elements of a zero-based system other than `0`
     form a one-based system, and its `+` is the restriction. This needs a
     subtype or a carrier set with `ClosedUnder`.

   Recommended: the shift as the tool in stage 7, and the positive part as
   a theorem when carrier sets exist. The marker's name is also open;
   `PositiveIntegers` is Feferman's word (3.6).
5. **Categoricity moves into scope.** Recommended: state 3.5 as a pair of
   homomorphisms that are inverse to each other, which needs no vocabulary
   from `Aim/Functions`.

### Files

Proposed, and settled only when each stage is written.

```text
Aim/PeanoSystem/Interface/PeanoSystem.lean      the class (present)
Aim/PeanoSystem/Interface/Iteration.lean        IsIteration
Aim/PeanoSystem/Theorems/Successor.lean         stage 1
Aim/PeanoSystem/Theorems/Recursion.lean         3.4 and recurse (present)
Aim/PeanoSystem/Theorems/Isomorphism.lean       3.5
Aim/PeanoSystem/Theorems/IndexedRecursion.lean  3.4′
Aim/PeanoSystem/Interface/Addition.lean         IsAddSucc
Aim/NumberSystems/NaturalNumbers/Theorems/      stage 6: Addition, Order
Aim/NumberSystems/PositiveIntegers/             stages 5 and 7
tests/PeanoSystem.lean                          the three non-examples
```

## Central algebraic laws

The algebraic laws (associativity, commutativity, identity, inverse,
distributivity) are mixin classes in `Aim/Algebra/Laws/Operation.lean`. They
moved there from the field file on 30 November 2026, and the file imports
nothing from the project. The lemmas that assume only those laws are in
`Aim/Algebra/Theorems/Operation.lean`.

Still deferred: bundles such as commutative monoid and commutative semiring,
built from the laws under `Aim/Algebra/Structures/`, with each number system
carrying a `Satisfies` certificate for the bundle it meets. The natural numbers are certified as a commutative
monoid under `+`, and later as a commutative semiring.

Trigger: the first proof of an algebraic law for the natural numbers, which
is `add_assoc` or `add_comm` once addition is defined. Stage 4 of the
[plan](#plan) places this work before additive arithmetic.

The general statements of these laws, for an arbitrary operation and with
their left and right versions, are designed in
[relations-functions-maps.md](relations-functions-maps.md#operations). That
design places them in the same file, `Laws/Operation.lean`.

Why it matters for imports: `Aim/Algebra/Archimedean.lean` imports the
natural-number interface for the cast. The import graph is acyclic today
because that interface imports nothing from `Algebra`. If natural-number
arithmetic had to import the field file to reach the laws, the two folders
would depend on each other. `Laws/Operation.lean` sits below both, so it
does not. `Laws/` and `Structures/` import no number system;
`Archimedean.lean` is the one Algebra file that does.
