# Peano Systems and the Natural-Number Interface

A **Peano system** (`Aim.PeanoSystem`, in `Aim/PeanoSystem/`) is a type with a
base element and a successor map satisfying three axioms: the base is not a
successor, successor is injective, and induction. It does not say what the
base element is called. The source is Feferman, *The Number Systems*,
Chapter 3.

**Direction since 3 December 2026: the natural-number work formalizes
Landau, *Foundations of Analysis*, Chapter I, as closely as possible.** His
order of topics, his statements and his proofs are followed; see
[following Landau](#following-landau). Where an earlier part of this file
says otherwise, that section governs.

Landau's natural numbers start at `1`. `Aim.NaturalNumbers` is a Peano
system whose base is written `0`, and it stays so: the chapter is
formalized for the zero-based system. Landau's own system is the nonzero
part of it. Seven of his 36 theorems need a nonzero hypothesis there; see
[base 0](#base-0-what-changes-in-landaus-chapter).

Theorems that do not depend on the name of the base, in particular
definition by recursion, are stated against `PeanoSystem`. Arithmetic and
order, whose defining equations do depend on it, are stated against the
marker for the base.

Behind the class is a **triple**: a carrier set `S`, a step `f` and a start
`a`, written `IsPeanoSystem S f a`. Induction, the iteration theorem and the
isomorphism theorem are stated for triples. The class is the triple on the
whole type and supplies the notation `succ n`. The design is in
[the triple](#the-triple-carrier-set-step-and-start), agreed with the user on
3 December 2026; no Lean file has been written for it.

Each construction owns a `Satisfies` certificate. Lean's kernel `Nat` is the
first construction (`Aim.LeanNat`) and the **default model**: the one fixed
type that other subjects name when they want the natural numbers. Outside
its construction it is known only through the contract, as `Aim.Set` is.
The set-based constructions (von Neumann, Zermelo) come later, each through
an adapter. See
[contract, default model and certificates](#contract-default-model-and-certificates).
Correspondence with Lean and Mathlib is checked only by the separate
`validation/mathlib` package.

## Scope

Required of the natural-number layer:

1. Recursion: the iteration theorem, `recurse`, and its two equations.
2. Addition: definition, defining equations, associative, commutative,
   identity, cancellation.
3. Order: `≤` and `<`, a total order, compatibility with successor and `+`.
4. The cast into a field, `natCast`, which lives with the Archimedean property.

The [plan](#plan) below orders this scope. The order of work is Landau's:
the axioms, addition, ordering, multiplication. Items 2 and 3 are his §2
and §3. Item 1 is not in Landau, who proves the existence of `+` and of
`*` directly; it is no longer on the path to arithmetic.

The plan also brings in what the earlier version of this file deferred:
recursion whose step sees the index, categoricity, strong induction with
the least-element principle, the one-based marker, and multiplication.

Still deferred until a consumer needs them: exponentiation (it is not in
Landau's Chapter I), recursion on a general well-founded relation, and the
first-order theory of addition as an object of logic, which belongs to
LOGIC-001.

The [cardinality design](cardinality.md) is a consumer. Counting needs the
order of item 3 (stage 1b). Countable sets need strong induction with the
least-element principle (stage 1b), multiplication or another way to pair
two numbers (stage 8), and categoricity (stage 3), so that "countable" does
not depend on the system of natural numbers.

## Plan

Written 30 November 2026 and tracked as NAT-001 in the root `TODO.md`. It is
a plan, not authorization to write the Lean files. Of its ten decisions,
nine were settled on 3 December 2026 and one is open; see
[open decisions](#open-decisions). The definitions below and the statements
marked *checked* were typechecked in a scratch file; no Lean file was added.

### Following Landau

Direction given by the user on 3 December 2026, after the sections on the
triple, the default model and order before addition were written: follow
Landau faithfully, as a formalization of the book.

Chapter I, "Natural Numbers", pp. 1–18, was read against the page for this
section on 3 December 2026. Page numbers are the printed ones.

| Landau | Pages | Content |
| --- | --- | --- |
| §1 Axioms 1–5 | 1–2 | `1` is a natural number; every `x` has exactly one successor `x'`; `x' ≠ 1`; `x' = y'` gives `x = y`; induction for a set `M` that contains `1` and is closed under the successor |
| §2 Theorems 1–3 | 3–4 | `x ≠ y` gives `x' ≠ y'`; `x' ≠ x`; if `x ≠ 1` there is exactly one `u` with `x = u'` |
| §2 Theorem 4, which is also Definition 1 | 4–5 | there is exactly one way to assign `x + y` so that `x + 1 = x'` and `x + y' = (x + y)'` |
| §2 Theorems 5–9 | 5–8 | `+` is associative; `+` is commutative; `y ≠ x + y`; `y ≠ z` gives `x + y ≠ x + z`; exactly one of `x = y`, `x = y + u` for some `u`, `y = x + v` for some `v` |
| §3 Definitions 2–5 | 9–10 | `x > y` means `x = y + u` for some `u`; `x < y` means `y = x + v` for some `v`; `≥` and `≤` are "or equal" |
| §3 Theorems 10–17 | 9–11 | exactly one of `x = y`, `x > y`, `x < y`; `>` and `<` are each other reversed, and so are `≥` and `≤`; transitivity of `<`, of the mixed forms and of `≤` |
| §3 Theorems 18–23 | 11–12 | `x + y > x`; adding `z` keeps `>`, `=`, `<`, and conversely; adding two inequalities |
| §3 Theorems 24–27 | 12–13 | `x ≥ 1`; `y > x` gives `y ≥ x + 1`; `y < x + 1` gives `y ≤ x`; every non-empty set of natural numbers has a least element |
| §4 Theorem 28, which is also Definition 6 | 14–15 | there is exactly one way to assign `x · y` so that `x · 1 = x` and `x · y' = x · y + x` |
| §4 Theorems 29–31 | 15–17 | `·` is commutative; `x (y + z) = x y + x z`; `·` is associative |
| §4 Theorems 32–36 | 17–18 | multiplying by `z` keeps `>`, `=`, `<`, and conversely; multiplying two inequalities |

The chapter has no exponentiation and no recursion theorem.

**What following him means here.**

- **His order of topics:** axioms, addition, ordering, multiplication. The
  order is defined from `+` (Definitions 2 and 3), after addition.
- **His numbering.** Each of his 36 theorems and 6 definitions is one Lean
  declaration, in his order, with his number in its docstring. Where he
  says a statement "need not be set down" (the reversed forms after
  Theorem 15, the right distributive law after Theorem 30), it is not a
  numbered theorem here either; it is added as a lemma only when a proof
  needs it.
- **Not his base.** *Superseded on 4 December 2026: his base, on a system
  of its own; see
  [Landau on his own one-based system](#landau-on-his-own-one-based-system).*
  Decided by the user later on 3 December 2026: the
  system starts at `0`, so that Lean's `Nat` is the model directly and
  the natural numbers are the ones every other subject uses. What this
  does to the chapter is in
  [base 0](#base-0-what-changes-in-landaus-chapter).
- **His proofs.** Each induction is written as he writes it: let `M` be the
  set of all `x` for which the statement holds, show `1 ∈ M`, show `M` is
  closed under the successor, conclude by Axiom 5. So Axiom 5 is used in
  its set form.
- **His existence proofs.** Theorem 4 has two parts: (A) for each `x` at
  most one function `y ↦ x + y` satisfies the two equations, by induction
  on `y`; (B) for each `x` one exists, by induction on `x`. Theorem 28 is
  "word for word the same". Neither uses a recursion theorem.
  *Checked:* both parts of Theorem 4 were proved in a scratch file on an
  abstract `PeanoSystem`, in a few lines each.
- **What his proofs take from the construction.** Theorems 6 and 29 cite
  "the construction in the proof of Theorem 4" (and 28) for `1 + y = y'`
  and `x' + y = (x + y)'` (and `1 · y = y`, `x' · y = x y + y`). In Lean
  these are lemmas placed after Theorem 4 and Theorem 28.

**What this changes in the rest of this file.**

| Earlier in this plan | Now |
| --- | --- |
| Order before addition (decision 7, stage 1b) | Reversed. The order is Landau's §3, after `+`. The successor-based order stays in this file as a checked alternative, and its agreement with Landau's order is a later theorem |
| Zero-based system first (the recommendation of decision 1) | Kept. For a few hours this plan said one-based first; the user then chose base `0` for the Landau work too |
| `+` exists by the iteration theorem (stages 2 and 6) | `+` exists by Landau's Theorem 4. The iteration theorem is not on the path to arithmetic |
| Exponentiation as stage 9 | Deferred again; it is not in Chapter I |
| The contract carries `+` and the construction supplies it | Kept (decision 10, settled). Landau's Theorem 4 is a theorem about that `+`, not its definition |

**What it does not change.** The triple, the generated sets, the iteration
theorem and the isomorphism of Peano systems are not in Landau. They stay
in the plan as work beside the book: the isomorphism theorem is what
justifies fixing one model, and the iteration theorem is the general tool
for definitions by recursion after Chapter I. The default model, the three
kinds of certificate and the algebra of adjectives and nouns also stay.
Each law Landau proves certifies one adjective: Theorem 5 is `IsAddAssoc`,
Theorem 6 is `IsAddComm`, Theorem 29 is `IsMulComm`, Theorem 30 is
`IsMulAdd`, Theorem 31 is `IsMulAssoc`.

**The Landau track.** This is the order of work. The right column gives
the stage of the [earlier table](#stages) that held the same material.

| Step | Landau | Needs | Earlier stage |
| --- | --- | --- | --- |
| L0 | §1: the zero-based contract `NaturalNumbers` (present), the `LeanNat` certificate proved, Axiom 5 in set form | nothing | 0 and 5 |
| L1 | Theorems 1–3 | L0 | 1 |
| L2 | Theorem 4 and Definition 1; Theorems 5–9 | L1 | 6 |
| L3 | Definitions 2–5; Theorems 10–27 | L2 | 1b |
| L4 | Theorem 28 and Definition 6; Theorems 29–36 | L3 | 8 |

**L0 was written on 3 December 2026 and proved by the user on 4 December 2026.**

- The contract
  `Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean` now
  carries `+` and `*` with four equations as fields: `add_base`,
  `add_succ`, `mul_base`, `mul_succ`. The base is written `0` through a
  `Zero` instance, which replaces the earlier `OfNat` instance (stage 5).
  `add_base` and `mul_base` are also the laws `IsAddZero` and `IsMulZero`,
  by instances.
- The `LeanNat` certificate supplies `Nat.add` and `Nat.mul`. Its seven
  proof fields are learner stubs: the three Peano axioms and the four
  equations.
- `Theorems/Axioms.lean` maps Landau's five axioms to the contract and
  states Axiom 5 for a set, `mem_of_zero_mem_of_succ_mem`, as a stub.
- All eight were proved in a scratch file, so each is provable as stated.
  `lake build` passes.

On 4 December 2026 the user proved the seven fields of the `LeanNat`
certificate; that file builds with no `sorry`. Axiom 5 for a set was
proved last, in both forms. It was stated on `PeanoSystem` that day, as
`PeanoSystem.mem_of_base_mem_of_succ_mem`, and the zero-based
`mem_of_zero_mem_of_succ_mem` is that theorem with `base` written `0`; see
[Landau on his own one-based system](#landau-on-his-own-one-based-system).

L1 (Theorems 1–3) was stated on 16 December 2026, on `PeanoSystem`, in
`Aim/PeanoSystem/Theorems/Successor.lean`: `succ_ne_succ`, `succ_ne_self`
and `existsUnique_succ_eq_of_ne_base`, with five more statements of the
same group. All eight are learner stubs, each proved in a scratch file.

Each step is definitions, then statements, then proofs, and the next step
starts when the one before it is proved. None of L0 to L4 needs
`Aim/Relations/Functions/Theorems/Graph.lean`, the triple or the iteration theorem.

**Addition stated on 4 December 2026.** On the user's instruction,
`Theorems/Addition.lean` states six theorems as learner stubs
(`zero_add`, `succ_add`, `add_assoc`, `add_comm`, `add_left_cancel`,
`add_right_cancel`), each of the five laws is an instance beside its
theorem, and `Satisfies/AddCancelCommMonoid.lean` declares the bundle
with no field written by hand. Theorems 4, 7 and 9 are not stated.
All six were proved on 5 December 2026: `zero_add`, `succ_add` and
`add_assoc` by the user, and `add_comm`, `add_left_cancel` and
`add_right_cancel` by Claude on the user's instruction. The file has no
`sorry`.

**Order stated on 4 December 2026.** On the user's instruction, the
contract carries `≤`, `<` and the decision of `a ≤ b`, with two
statements that pin the order; the `LeanNat` certificate supplies Lean's
own and has the two statements as learner stubs. `Theorems/Ordering.lean`
states five theorems as learner stubs (`le_refl`, `le_trans`,
`le_antisymm`, `le_total`, `add_le_add_left`), each is a law by an
instance beside it, and `Satisfies/TotalOrder.lean` declares the bundle
with no field written by hand. The theorems about `<`, Theorem 10 as
"exactly one of three" and Theorem 27 are not stated. The details are in
[writing with Lean's notation](#writing-with-leans-notation-numerals-and-the-order).

**Order of work revised 5 December 2026.** Finish addition on the natural
numbers at base `0`, then begin light metric topology over the project's
complete ordered field `R`, followed by analysis, concrete `R^n` linear
algebra, and ODE together. Supply the natural-number order/index facts
needed for sequences as they arise. ALG-001 and RAT-001 remain separate
work, not prerequisites to this start. Introduce definitions and examples
incrementally, with only the infrastructure the current material needs.
The scope and conditions are recorded under NAT-001 and ANA-001 in root
`TODO.md`. The table above is no longer the order. Natural-number
multiplication and Landau's chapter on the counting numbers come when a
later subject needs them or when the user returns to them. This roadmap
update does not authorize adding Lean statements or solving learner proofs.

**After Chapter I.** Landau's later chapters are the fractions, the cuts,
the real numbers and the complex numbers. They are outside this file.

### Landau on his own one-based system

Decided by the user on 4 December 2026: Landau's chapter is separated from
the zero-based natural numbers. It is formalized exactly as he wrote it,
for a one-based system, first called the whole numbers, `W`, and named the
counting numbers later the same day (open point 1 below). No statement
gains a hypothesis and no counterexample is needed, so each Lean
declaration maps back to one statement of the book.

**What this supersedes.**

| Earlier | Now |
| --- | --- |
| The chapter at base `0` (decision 1 as last settled; "not his base" above) | The chapter at his base `1`, on `W` |
| Landau's system is one later certificate on the nonzero elements, not a second development (decision 4, stage 7) | Landau's system is the development. Its relation to the nonzero elements of the zero-based system is a later theorem |
| The seven theorems with a nonzero hypothesis, each with a counterexample | Not on the Landau track. The [base 0](#base-0-what-changes-in-landaus-chapter) section stays as the guide for the zero-based arithmetic, when that is written |
| Landau track L0: the zero-based contract and the `LeanNat` certificate | L0: the one-based contract, a model with its certificate, Axiom 5 for a set. L1 to L4 are as in the table above, in his statements |

**What it does not change.** The zero-based contract `NaturalNumbers`,
the `LeanNat` certificate (proved on 4 December 2026) and
`mem_of_zero_mem_of_succ_mem` stay as they are. The zero-based system is
still the one other subjects are planned to use.

**What it leaves without a source.** The arithmetic and the order of the
zero-based system were to come from the Landau track. They no longer do.
Three ways to supply them, none chosen:

1. Prove them again for the zero-based contract after the chapter, by the
   same proofs, with the base 0 section as the list of what differs.
   Recommended: it needs nothing new.
2. Build the zero-based system from `W` by adding a zero. Landau does not
   do this in Chapter I.
3. Let the later subjects use `W`. Sequences indexed from `1` are common
   in analysis; counting finite sets wants `0`.

**Checked in a scratch file on 4 December 2026**, none of it in the
repository:

- A contract for `W`: a `PeanoSystem` with `+` and `*` and Landau's four
  equations, `x + 1 = succ x`, `x + succ y = succ (x + y)`, `x * 1 = x`
  and `x * succ y = x * y + x`, with the base written `1` through a `One`
  instance.
- A model: an inductive type of its own with the constructors `one` and
  `succ`, and `+` and `*` defined by recursion on the second argument by
  those four equations. The three Peano fields are proved as for
  `LeanNat`, and the four equations hold by `rfl`.
- Theorems 1 and 2 stated and proved on `PeanoSystem`, and Theorem 3
  stated there. They use only the base and the successor, so one statement
  serves both systems, and on `W` the base reads `1`.

**Open, with a recommendation each.**

1. **The name.** The user's first words were "the whole numbers" and
   `W`. In common school usage the whole numbers are `0, 1, 2, …` and the
   natural numbers are `1, 2, 3, …`, which is the reverse. Landau calls his
   numbers the natural numbers; Feferman calls them the positive integers.
   *Later on 4 December 2026* the user said he is torn and named "counting
   numbers" as a candidate. He also said why both systems are kept: many
   textbooks are one-based, so for teaching there is a one-based system and
   a zero-based system. Recommended: "counting numbers". It is the one
   candidate that every reader takes to start at `1`, and it does not use
   the integers, which are not built.
   *Settled by the user on 4 December 2026:* the counting numbers. The
   natural numbers are the zero-based system and the counting numbers are
   the one-based system. Where this section says `W` or "the whole
   numbers", read the counting numbers. The Lean names (the contract, the
   letter for a system of counting numbers, the model) are chosen when the
   contract is written, and `Aim/Common/conventions.json` gains its entry
   then.
2. **The model.** The inductive type above (recommended: its definitions
   are Landau's equations and it does not depend on the zero-based system);
   the nonzero elements of `LeanNat` as a subtype; or Lean's `Nat` read
   shifted by one.
   *Note, 4 December 2026:* the user said the counting numbers should be
   "the same as NaturalNumber just with a different Base". For the model
   this cannot be Lean's `Nat` itself with base `1`: on the whole type
   induction fails, because the property `n ≠ 0` holds at `1` and passes to
   successors and is false at `0` (*checked*). Read here as the inductive
   type above, which is `Nat` with its first constructor named `one`, and
   whose certificate has the same seven fields and the same proofs. Not
   confirmed by the user.
   *Settled by the user, later on 4 December 2026:* the counting numbers
   are not built on `LeanNat`, neither as its nonzero elements nor read
   shifted. `LeanNat` is the construction that is Lean's `Nat`, and it is
   a construction of the natural numbers only. The counting numbers get a
   construction of their own that supports induction, with a certificate,
   and more constructions may follow, as for the integers and the real
   numbers later. The inductive type above is such a construction: Lean
   generates its induction principle, so none has to be written by hand.
   By the existing layout it goes in a folder of its own under
   `Aim/NumberSystems/CountingNumbers/Constructions/`, beside an
   `Interface/` and a `Theorems/` folder. Its name is chosen when it is
   written. That the counting numbers are the nonzero natural numbers is
   then a later theorem between two contracts, not a construction.
   *Decided by the user, later again the same day:* the construction of
   the counting numbers is set-based, "like Zermelo or von Neumann"
   numerals, and not the inductive type. The natural numbers are the
   system implemented by Lean's `Nat`. This is the kind of construction
   whose induction has to be written, which is what the user meant
   earlier. See
   [numerals as sets](#numerals-as-sets-for-the-counting-numbers).
3. **Where Axiom 5 for a set and Theorems 1–3 are stated.** On
   `PeanoSystem`, once for both systems (recommended), or on `W` only, with
   `1` in the statement as the book has it.
   *Settled by the user on 4 December 2026 for the axioms:* on
   `PeanoSystem`, with the first number written `base`. Written the same
   day: `Aim/PeanoSystem/Theorems/Axioms.lean` reads Landau's five axioms
   on any Peano system and states Axiom 5 for a set,
   `PeanoSystem.mem_of_base_mem_of_succ_mem`, as a stub. The zero-based
   `mem_of_zero_mem_of_succ_mem` is kept as that theorem with `base`
   written `0`, also a stub. Both were proved in a scratch file. The user
   spoke of the axioms; Theorems 1–3 are read here as going the same way
   and are not written.
4. **Decision 10 for `W`.** The contract carries `+` and `*` and Theorem 4
   is an existence and uniqueness theorem (recommended: it is settled and
   Theorems 5 to 36 are the same either way), or, since the aim is now the
   book exactly, `+` is defined from Theorem 4 as Definition 1 says.
   *Settled by the user on 4 December 2026:* the contract, with the same
   shape as `NaturalNumbers`: a `PeanoSystem` with `+` and `*` and four
   equations. The two successor equations are the same in both contracts.
   The two base equations differ, and not only in the name of the base:

   | | Natural numbers | Counting numbers |
   | --- | --- | --- |
   | `add_base` | `a + 0 = a` | `a + 1 = succ a` |
   | `mul_base` | `a * 0 = 0` | `a * 1 = a` |

   *Checked in a scratch file:* the contract in this shape, the base
   written `1` through a `One` instance, and `mul_base` as the law
   `IsMulOne` by an instance.
5. **The algebra `W` certifies.** `W` under `+` has no identity, so it is
   a commutative semigroup with cancellation and not a monoid; under `*`
   it is a commutative monoid. The bundles written in stage 4 for the
   zero-based system (`AddCancelCommMonoid`, `CommSemiring`) do not apply
   to `W`.
   *Settled by the user on 4 December 2026:* the two systems differ only
   in which law classes they have instances of. With the classes of
   `Aim/Algebra/Laws/Operation.lean`:

   | Law class | Natural numbers | Counting numbers |
   | --- | --- | --- |
   | `IsAddAssoc`, `IsAddComm` | yes | yes |
   | `IsAddLeftCancel`, `IsAddRightCancel` | yes | yes |
   | `IsMulAssoc`, `IsMulComm` | yes | yes |
   | `IsMulAdd`, `IsAddMul` | yes | yes |
   | `IsMulOne`, `IsOneMul` | yes | yes; `IsMulOne` is the contract's `mul_base` |
   | `IsAddZero`, `IsZeroAdd` | yes; `IsAddZero` is the contract's `add_base` | no: there is no `0` |
   | `IsMulZero`, `IsZeroMul` | yes; `IsMulZero` is the contract's `mul_base` | no: there is no `0` |

   The base equation `a + 1 = succ a` of the counting numbers is not one
   of the general laws. Of the bundles that exist, the counting numbers
   are an `AddSemigroup` and a `CommMonoid`. No bundle exists for a
   commutative semigroup with cancellation, and none is added until a
   theorem needs it.

No Lean file was changed for this decision.

### Writing with Lean's notation: numerals and the order

Asked by the user on 4 December 2026, before addition is built: can one
write `m + 4 = n` for natural numbers `m` and `n`, and should the order
be carried by the contract as `+` is. Everything below was run in a
scratch file against the repository; nothing was added to it.

**As the repository stands.**

| Written | On any system `N` | On `LeanNat` |
| --- | --- | --- |
| `m + 0 = n`, `m + succ (succ 0) = n` | elaborates | elaborates |
| `m + 4 = n`, `m + 1 = n` | fails: no numeral `4` or `1` | fails the same way |
| `m + succ (succ 0) = succ (succ m)` by `rfl` | not by `rfl`; from the contract | holds by `rfl` |
| a Lean fact with `exact`, such as `Nat.add_comm a b` | does not apply | accepted |
| `omega`, `simp` with Lean's lemmas | do not apply | fail: they do not see through `LeanNat` |
| a Lean `Nat` used as a `LeanNat`, and back | does not apply | accepted |

The last three rows are by design: outside its construction `LeanNat` is
known only through the contract, so Lean's own library for `Nat` is not
meant to reach it.

**What makes `m + 4 = n` elaborate.** One instance on the contract,
`One N` as `succ 0`. `Aim/Algebra/Numerals.lean` then gives every literal
from `2` upward to any type with a `1` and a `+`, as that many ones added.
*Checked:* with that instance `m + 4 = n` and `m + 1 = n` elaborate on any
system and on `LeanNat`; `(1 : N) = succ 0` and `(2 : N) = 1 + 1` hold by
`rfl`; on `LeanNat`, `2 + 2 = 4` and `m + 2 = succ (succ m)` hold by
`rfl`. On an abstract system `2 + 2 = 4` is not `rfl`: it is proved from
the contract, and the general fact is `numeral_add` in the numerals file,
which is an open proof.

This is the `1` that the user decided against earlier the same day. The
instance is not a second base, not a field of the contract and not a
constant of a construction: it is notation for `succ 0`, declared once.
It is also what `Monoid` and `CommSemiring` need. Whether to allow it is
the user's decision; without it there are no numerals on the natural
numbers.

*Later on 4 December 2026* the user said he sees no issue with a `1` on
the natural numbers that is `succ` of the base, and asked where it and
the numerals should live. Checked then:

- No import cycle. `Aim/Algebra/Numerals.lean` imports only
  `Aim/Algebra/Laws/Operation.lean`, which imports only the definition of
  a binary operation, and the contract already imports that laws file. The one file
  of `Aim/Algebra` that imports a number system is `Archimedean.lean`.
  So the two folders refer to each other, and no file does.
- Where `1` is declared. Recommended: in the contract file, beside the
  `Zero` instance, as `succ 0`. That is where the base gets its name
  today; a construction supplies the base and the successor, and the
  names `0` and `1` are given once for every construction. A `1` supplied
  by each construction would be a field with the law `1 = succ 0` to
  prove each time.
- Where the numerals are defined. Recommended: where they are, once, for
  any type with a `1` and a `+`. A second definition inside a
  construction would give that type two readings of the literal `4`,
  equal and not the same term, so a theorem stated with one would not
  rewrite a goal written with the other. Moving the definition and its
  instance to `Aim/Common` is possible, since they need only Lean's `One`
  and `Add`; `numeral_add` would stay in `Aim/Algebra`, since it needs
  associativity. Nothing needs the move.

*Settled by the user the same day, and written:* `1` is declared in the
contract file beside `0`, once for every construction, as `succ 0`. The
contract file now has the `One` instance and `one_eq_succ_zero`, proved by
`rfl`, and imports the numerals file, so `m + 4 = n` can be written on
any system. `tests/NaturalNumbers.lean` checks that it elaborates, what
the numerals denote, and that `2 + 2 = 4` holds by `rfl` on `LeanNat`.
This reverses "no `1` on the natural numbers" of earlier that day; `1` is
still not a base, a field or a constant of a construction. The numerals
are not moved and no construction defines its own.

**The order carried by the contract.** Recommended, for the same reasons
as `+` (decision 10): the contract has `≤` and `<` as data, a construction
supplies them, and laws pin them down. Landau's Definitions 2 to 5 are
then laws and not definitions, as his Definition 1 already is.

*Checked* with a scratch class that adds to the contract `≤`, `<`, the law
`a ≤ b ↔ ∃ u, b = a + u` and the law `a < b ↔ a ≤ b ∧ a ≠ b`:

- `LeanNat` supplies Lean's `Nat.le` and `Nat.lt` and proves both laws in
  a few lines.
- On `LeanNat` the order is decidable, so `2 ≤ 4` holds by `decide` and
  `if a ≤ b then a else b` is accepted.
- On any system, `a ≤ a` and "`m + 4 = n` gives `m ≤ n`" are proved from
  the law.

The alternative is to define `≤` from `+` in the contract file, with no
field. *Checked:* that order on `LeanNat` is not Lean's (`Nat.le_refl`
is rejected) and is not decidable, so `if` and `decide` do not work until
decidability is supplied separately. Which two laws pin the order is not
settled; the base 0 form of Landau's Definition 2 is
`a < b ↔ ∃ u, u ≠ 0 ∧ b = a + u`.

*Settled by the user, later on 4 December 2026:* the contract carries the
order. The natural numbers are `(N, +, *, <, ≤)`, with equality taken
from the logic. Not written. Still open inside it: which laws pin `≤` and
`<`.

*Settled by the user the same day:* the decision of `a ≤ b` is treated
like `+`. The contract carries it as data and a construction supplies it;
for `LeanNat` it is Lean's own. So `if a ≤ b` and `max` work on any
system of natural numbers. Not written.

*Written later on 4 December 2026, on the user's instruction.* The
contract is now

```lean
class NaturalNumbers (N : Type u)
    extends PeanoSystem N, Add N, Mul N, LE N, LT N, LEDecidable N where
  ...
  le_iff_exists_add : ∀ a b : N, a ≤ b ↔ ∃ d : N, b = a + d
  lt_iff_le_not_le : ∀ a b : N, a < b ↔ a ≤ b ∧ ¬b ≤ a
```

*Since 9 December 2026 the class extends `NaturalNumberMultiplication N`
in place of `PeanoSystem N, Add N, Mul N`; see
[the contract in layers](#the-contract-in-layers). The two order
statements are unchanged.*

The two statements that pin the order were chosen when it was written,
and the choice is open to the user's review:

- `≤` is pinned by Landau's Definition 3 read at base `0`: `b = a + d`
  for some `d`, where `d` may be `0`. Every theorem about `≤` is proved
  from this one statement and addition.
- `<` is pinned by the statement that `Preorder` asks for,
  `a < b ↔ a ≤ b ∧ ¬b ≤ a`, so the contract supplies that law directly and
  no theorem is needed for it. Landau's own form for base `0`,
  `a < b ↔ ∃ d, d ≠ 0 ∧ b = a + d`, and the form `a ≤ b ∧ a ≠ b`, are
  then theorems, not yet stated.

The two statements determine the order: two orders that both satisfy them
hold of the same pairs.

What was written with it:

- `LeanNat` supplies `Nat.le`, `Nat.lt` and `Nat.decLe`. Its two new
  proof fields are learner stubs, so the certificate, which the user had
  finished, has two open fields again.
- `Theorems/Ordering.lean`: five learner stubs, `le_refl`, `le_trans`
  (Theorem 17), `le_antisymm` and `le_total` (the two halves of
  Theorem 10 for `≤`) and `add_le_add_left` (Theorem 19 for `≤`), each
  followed by its law instance.
- `Satisfies/TotalOrder.lean`: any system of natural numbers is a
  `TotalOrder`, with no field written by hand. `PartialOrder` and
  `Preorder` follow.
- `tests/NaturalNumbers.lean` checks that `≤` and `<` can be written,
  that `if a ≤ b`, `max` and `min` are accepted on any system, that
  `2 ≤ 4` holds by `decide` and `max 2 4 = 4` by `rfl` on `LeanNat`,
  that the bundles follow, that the `≤` and `<` of the bundle are the
  contract's, and that the short names `le_refl`, `le_trans`,
  `le_antisymm`, `le_total` and `le_max_left` apply to the natural
  numbers.

All seven stubs were proved in a scratch file against the contract as it
now stands, so each is provable as stated. `le_antisymm` and `le_total`
each use an induction inside the proof: that `a + b = 0` gives `b = 0`,
and that a number is `0` or a successor (Landau's Theorem 3). Neither is
stated as its own theorem.

Not written: the theorems about `<`; Theorem 10 as "exactly one of
three", for which no form is fixed; Theorem 27; a bundle that joins `+`
and `≤`; and anything for `*`.

### Numerals as sets, for the counting numbers

Decided by the user on 4 December 2026: the counting numbers are
constructed as sets, by Zermelo's or von Neumann's numerals. Which of the
two is not decided.

| | Successor of `x` | Axiom 4, `succ` is injective | The numeral as a set |
| --- | --- | --- | --- |
| Zermelo | `{x}` | immediate: `{x} = {y}` gives `x = y` | has one element |
| von Neumann | `x ∪ {x}` | needs that no numeral is an element of itself, by regularity or by induction | the set of all smaller numerals |

The carrier is the smallest set that contains the base and is closed
under the successor. That is a generated set, and its induction principle
is `generatedSet_induction`, which is proved.

*Checked in a scratch file:* for any type of sets with a base `b` and a
singleton operation, the set generated from `b` by the singleton contains
`b`, is closed under the singleton, and satisfies Axiom 5 for a set. The
proofs cite only `Aim/Induction/GeneratedSet.lean` and the membership
lemmas. Axioms 3 and 4 are then two facts about that type of sets: a
singleton is not the base, and the singleton is injective.

**What the construction needs that does not exist.**

1. A type of sets in which a set can be an element of a set, with the
   empty set and singletons. `Aim.Set X` is a set of elements of a type
   `X`, so `{x}` for a set `x` is of another type. This is SET-002, which
   is deferred; `ZFCSet.lean` has no declarations.
2. The carrier as a generated set and the triple `IsPeanoSystem S f a`
   ([the triple](#the-triple-carrier-set-step-and-start)); neither is
   written.
3. The step from a carrier set to the contract, which is a class on a
   type. This is decision 6 and the adapters of SET-002.
4. `+` and `*` on the carrier. A set-based construction cannot define
   them by recursion on a constructor. They come from the existence half
   of Landau's Theorems 4 and 28, or from the iteration theorem. So this
   certificate is where the existence half is used.

**The certificate comes in two stages** (16 December 2026). The
constructions stay side by side under `Constructions/`, as `LeanNat` and
`Zermelo` are now, and the Peano folder gets no `Constructions/` of its
own: every construction is built to be a number system, and its
certificate contains the Peano one. `LeanNat` gives its certificate in one
step, because `Nat` already has `+`. A set-based construction cannot: it
has no `+` until it is a Peano system. So it certifies in the same folder
in two files.

1. `Satisfies/PeanoSystem.lean`: the Peano certificate as a triple,
   `IsPeanoSystem S f a`, with `S` the set of numerals. The carrier is a
   set here and not a type, which is what the triple is for. This is where
   the axiom of infinity is used, as a field of the set theory interface
   (SET-002) and not as a Lean `axiom`. Existence is then immediate, with
   the triple as the witness.
2. `Satisfies/NaturalNumbers.lean` (or `CountingNumbers.lean`): `+`, `*`
   and the rest, built on the first stage.

*Checked in a scratch file* on a small inductive type standing in for the
construction: the Peano certificate alone gives existence with no axioms;
addition defined by `recurse` on it gives a `NaturalNumberAddition`
certificate whose Peano system is the first stage by `rfl`, and
`AddCancelCommMonoid` follows with nothing more written. That second stage
depends on `recursion` in `Aim/PeanoSystem/Theorems/Recursion.lean`, which
is `sorry`. Also checked: on `LeanNat` the one certificate gives the Peano
system, `AddCancelCommMonoid`, `CommMonoid`, `CommSemiring`, `LinearOrder`
and `IsOrderedAddMonoid`, each with only `propext` under `#print axioms`.
Neither file of the two stages is written.

**What does not wait for it.** Landau's theorems are proved from the
contract, so they need the contract and no construction. A contract with
no certificate is not known to be satisfiable; the inductive type checked
on 4 December 2026 shows that this one is, and it stays in scratch.

Recommended: Zermelo's numerals for the first certificate, because its
three Peano proofs are short, and von Neumann's as a second construction
when counting wants a numeral that is a set of that many elements. Not
settled.

### Base 0: what changes in Landau's chapter

*Since 4 December 2026 this section is not on the Landau track; see
[Landau on his own one-based system](#landau-on-his-own-one-based-system).
It is kept as the guide for the zero-based arithmetic.*

Decided by the user on 3 December 2026. The chapter is formalized for a
system that starts at `0`. The analysis below was done by hand against the
chapter as read; none of it is checked in Lean.

**The reading that makes it work.** Landau's natural numbers are the
nonzero elements of the zero-based system. Every one of his 36 theorems is
true there when his variables range over nonzero elements. So nothing of
his is lost: a zero-based theorem either says the same for all elements,
which is more than he says, or says it with the smallest nonzero
hypothesis that still works.

**The two definitions by equations.**

| | Landau | Zero-based |
| --- | --- | --- |
| Addition (Theorem 4) | `x + 1 = x'`, `x + y' = (x + y)'` | `x + 0 = x`, `x + y' = (x + y)'` |
| Multiplication (Theorem 28) | `x · 1 = x`, `x · y' = x · y + x` | `x · 0 = 0`, `x · y' = x · y + x` |

His two-part proof of existence keeps its shape; the base case changes.
The lemmas his proofs take "from the construction" become `0 + y = y` and
`x' + y = (x + y)'`, and `0 · y = 0` and `x' · y = x · y + y`.

**The order.** Definitions 2 and 3 say `x > y` when `x = y + u`. With `0`
present, `u` must be nonzero, or `>` would mean "greater or equal" and the
failures would run through the whole of §3. With that one change, exactly
the seven theorems below change and no others.

**The seven theorems that change.**

| Theorem | Landau | Zero-based | Why his form fails at `0` |
| --- | --- | --- | --- |
| 7 | `y ≠ x + y` | if `x ≠ 0` | `x = 0` |
| 9 | exactly one of `x = y`, `x = y + u`, `y = x + v` | `u` and `v` nonzero | `u = 0` makes the first two overlap |
| 18 | `x + y > x` | if `y ≠ 0` | `y = 0` |
| 24 | `x ≥ 1` | `x ≥ 0`; and `x ≥ 1` if `x ≠ 0` | `x = 0` |
| 32 | `x > y` gives `x z > y z`, and the same for `<` | if `z ≠ 0` | `z = 0` |
| 33 | `x z = y z` gives `x = y` | if `z ≠ 0` | `z = 0` |
| 35 | `x ≥ y` and `z > u` give `x z > y u`; `x > y` and `z ≥ u` give the same | if `x ≠ 0` in the first form, `z ≠ 0` in the second | `x = y = 0`; `z = u = 0` |

Theorem 34 keeps its statement; its proof needs one adjustment where a
factor may be `0`.

**Unchanged in statement:** Theorems 1–3, 5, 6, 8, 10–17, 19–23, 25–27,
29–31, 34 and 36. Theorem 3 reads the same with `0` in place of `1`.

**How each of the seven is written.** Two declarations.

1. The theorem, with the hypothesis, under Landau's number. For Theorem 7:
   if `x ≠ 0` then `y ≠ x + y`. Its docstring says that Landau has no `0`
   and so needs no hypothesis.
2. A counterexample showing that the hypothesis cannot be dropped. For
   Theorem 7: it is false that `y ≠ x + y` for all `x` and `y`, by `x = 0`
   and `y = 0`.

The second is named and described as a counterexample. Landau's theorem
does not fail; its literal transcription at base `0` does.

**What is added to his list.** `0 + x = x`; `x + 1 = x'`; `1 · x = x`;
`x · 1 = x`; `0 · x = 0`; and if `x · y = 0` then `x = 0` or `y = 0`, on
which Theorem 33 at base `0` rests. These are the identity and absorbing
adjectives of [stage 4](#algebraic-underpinnings-stage-4).

**Landau's own system, later.** It is not a second development. It is one
certificate: the nonzero elements, with the successor and the start `1`,
are a Peano system, `IsPeanoSystem {n | n ≠ 0} succ 1` (not typechecked).
His 36 theorems for it are not proved again. Each is a zero-based theorem
with its variables restricted to nonzero elements. What that takes:

- a sum and a product of nonzero elements are nonzero;
- `x + 1 = x'` and `x · 1 = x`, his defining equations, as lemmas;
- where his theorem asserts that a number exists (Theorems 3, 9 and 27),
  that the number found is nonzero.

Lean does not carry a theorem across the certificate by itself, so a
statement in Landau's form is written out only where it is wanted. The
certificate needs the carrier-set form of the triple (decision 6).

### What Feferman does

Feferman's system is one-based throughout Chapter 3, "The Positive
Integers". Page numbers are the printed ones.

| Item | Page | Statement | In this project |
| --- | --- | --- | --- |
| 3.1 Definition | 65 | A Peano system `(P, Sc, 1)`: (i) `Sc x ≠ 1`; (ii) `Sc` is one-to-one; (iii) a subset containing `1` and closed under `Sc` is all of `P` | `PeanoSystem` with `base_not_succ`, `succ_injective`, `induction` (present) |
| 3.2 Axiom | 65 | There exists at least one Peano system | Not an axiom. For triples, as he states it: `PeanoSystem.exists_isPeanoSystem` and `LeanNat.exists_isPeanoSystem`, as proved as the stub `PeanoSystem.isPeanoSystem`. For the class: `PeanoSystem.exists_of_instance` and `LeanNat.exists_peanoSystem`, proved |
| Three systems | 65–66 | Each satisfies two of the conditions and fails the third | Not written (stage 0) |
| 3.3 Theorem | 66 | Every element is `1` or the successor of a unique element | `PeanoSystem.eq_base_or_exists_succ` and `existsUnique_succ_eq_of_ne_base`, learner stubs in `Theorems/Successor.lean` (16 December 2026) |
| 3.4 Theorem | 68 | For a set `S`, an element `c` and a function `G` on `S`, there is a unique `F` with `F 1 = c` and `F (Sc x) = G (F x)` | `recursion` is stated and is `sorry`; uniqueness is a comment |
| 3.4′ Theorem | 70 | The same with `F (Sc x) = G (x, F x)` | Not written (stage 3) |
| 3.5 Theorem | 71 | Any two Peano systems are isomorphic | Not written (stage 3) |
| 3.6 Convention | 72 | Fix one Peano system and call it the positive integers | A marker class (stage 5) |
| Exercise 3.1.1 | 72 | `Sc x ≠ x` | `PeanoSystem.succ_ne_self`, a learner stub in `Theorems/Successor.lean` (16 December 2026) |
| 3.7, 3.7′ Theorems | 74–75 | Recursion with a parameter: `F (x, 1) = H x` and `F (x, Sc y) = G (x, F (x, y))` | No theorem is needed: apply 3.4 once for each `x` |
| 3.8 Definition | 75 | Addition: `x + 1 = Sc x` and `x + Sc y = Sc (x + y)` | Not written (stage 7) |
| 3.9 Theorem | 75 | Addition is associative | Not written (stages 6 and 7) |

§3.3, "Order", p. 82 onward, has not been read for this plan.

### The triple: carrier set, step and start

Agreed with the user on 3 December 2026. Feferman's Peano system is a triple
`(P, Sc, 1)`. The project keeps that shape: a carrier set `S` of elements of
a type `X`, a step `f : X → X` and a start `a : X`, passed as three plain
arguments. Nothing is bundled.

The reason is to prove induction and recursion once, for any step and any
start, and to have the class `PeanoSystem N` as the case where `S` is the
whole type. The names below are proposed and are settled when the files are
written.

**Written on 16 December 2026**, on the user's instruction that the Peano
certificate of a construction is the triple. The names below were kept.

The triple uses the selected models on `X` for the carrier, `X × X` for
the graph and `Set X` for the collection of closed sets. The two
`exists_isPeanoSystem` theorems exhibit a type `X` that works for every
such selection. After obtaining the type, specialize the witness to the
desired models to obtain `S`, `f`, `a` and their certificate. The design
sketches below omit the model parameters.

| What | File | State |
| --- | --- | --- |
| `stepFrom`, `generatedFrom` and five theorems (layer A, without forward and backward induction as named instances) | `Aim/Induction/GeneratedFrom.lean` | definitions written; the five theorems are learner stubs |
| `IsPeanoSystem S f a` (layer B) | `Aim/PeanoSystem/Interface/IsPeanoSystem.lean` | written |
| `IsPeanoSystem.start_mem`, `step_mem`, `induction`, and `PeanoSystem.isPeanoSystem` (the class is one triple) | `Aim/PeanoSystem/Theorems/IsPeanoSystem.lean` | four learner stubs |
| `PeanoSystem.exists_isPeanoSystem`, `LeanNat.isPeanoSystem`, `LeanNat.exists_isPeanoSystem` | `Theorems/Existence.lean` and the `LeanNat` certificate | proved from `PeanoSystem.isPeanoSystem`, so as proved as that stub |

One statement differs from the block below: the step of
`generatedFrom_induction` also has the hypothesis
`x ∈ generatedFrom a R`, and the step of `IsPeanoSystem.induction` has
`x ∈ S`. A step on a carrier set needs it to use the other two fields. All
nine stubs were proved in a scratch file against the definitions as
written, citing only proved theorems; `#print axioms` reported `propext`
for eight and `propext` and `Quot.sound` for `PeanoSystem.isPeanoSystem`.
Not written: the iteration theorem on a triple, the isomorphism, the three
non-examples, and the step from a triple on a carrier set to the class
(decision 6).

**Layer A: generated from a start along a step.** The step is a relation,
so that a step can be followed in either direction.

```lean
/-- One step from `S`: the start, and every `y` that `R` relates to an
element of `S`. -/
def stepFrom {X : Type u} (a : X) (R : Relation X X) (S : Set X) : Set X :=
  {y | y = a ∨ ∃ x : X, x ∈ S ∧ (x, y) ∈ R}

/-- The set generated from `a` by the step relation `R`. -/
def generatedFrom {X : Type u} (a : X) (R : Relation X X) : Set X :=
  generatedSet (stepFrom a R)

/-- **Induction along a step relation.** -/
theorem generatedFrom_induction {X : Type u} {a : X} {R : Relation X X} (P : X → Prop)
    (start : P a) (step : ∀ x y : X, P x → (x, y) ∈ R → P y) :
    ∀ x : X, x ∈ generatedFrom a R → P x
```

`stepFrom a R` is a monotone operator, so every theorem of
`Aim/Induction/GeneratedSet.lean` applies. Two instances:

| Direction | Step relation | Hypothesis of the step | Conclusion |
| --- | --- | --- | --- |
| Forward | `graph f` | `P x → P (f x)` | `P` on `generatedFrom a (graph f)` |
| Backward | `(graph f).inverse` | `P (f k) → P k` | `P` on `generatedFrom n (graph f).inverse` |

Backward induction from `n` runs through `n`, the element whose step is `n`,
and so on down. It needs no predecessor function and no Peano axiom. When
the order exists, `k ∈ generatedFrom n (graph succ).inverse` is `k ≤ n`.

`Graph.inverse` is in the
[relations design](relations-functions-maps.md) and is not written; this is
its first consumer.

**Layer B: the Peano triple.**

```lean
/-- A Peano system: a set `S`, a step `f` and a start `a`. -/
structure IsPeanoSystem {X : Type u} (S : Set X) (f : X → X) (a : X) : Prop where
  generated : S = generatedFrom a (graph f)
  start_not_step : ∀ x : X, x ∈ S → f x ≠ a
  step_injective : ∀ x y : X, x ∈ S → y ∈ S → f x = f y → x = y
```

What the carrier set needs:

| Requirement | Status |
| --- | --- |
| The start belongs to `S` | a theorem, from `generated` |
| `S` is closed under the step | a theorem, from `generated` |
| Induction over `S` | a theorem, from `generated` |
| The step is defined and well defined on `S` | automatic: `f` is a Lean function |

"Well defined" is an obligation only where the step is given as a set of
pairs, as in ZFC. There it means total on `S` and single-valued, the two
properties of `Aim/Relations/Graph/Interface/FunctionGraph.lean`.

The class is one triple: `IsPeanoSystem Set.univ succ PeanoSystem.base`
holds for every `[PeanoSystem N]`. Arithmetic is written against the class,
with `succ n` and no hypothesis `n ∈ S`.

**What a generated set gives and what it does not.** Induction needs only
`generated`. Recursion needs all three fields.

| Triple | Induction | Recursion |
| --- | --- | --- |
| The nonpositive integers with the predecessor and `0` | yes | yes: it is a Peano system |
| Down from `n` to the base (backward induction) | yes | no: a finite chain is not a Peano system |
| The hours of a clock, `(ℤ/3, +1, 0)` | yes | no: no function to a Peano system respects the step |

A function defined down a finite chain comes later from forward recursion,
when subtraction or the order exists.

**The iteration theorem on a triple.** The function is known only on `S`,
so uniqueness is agreement on `S`.

```lean
/-- `φ` is the iteration of `g` from `b` along the triple `(S, f, a)`. -/
def IsIterationOn {X : Type u} {Y : Type v} (S : Set X) (f : X → X) (a : X)
    (b : Y) (g : Y → Y) (φ : X → Y) : Prop :=
  φ a = b ∧ ∀ x : X, x ∈ S → φ (f x) = g (φ x)

theorem IsPeanoSystem.exists_isIterationOn {X : Type u} {Y : Type v}
    {S : Set X} {f : X → X} {a : X} (h : IsPeanoSystem S f a) (b : Y) (g : Y → Y) :
    ∃ φ : X → Y, IsIterationOn S f a b g φ

theorem IsPeanoSystem.isIterationOn_unique {X : Type u} {Y : Type v}
    {S : Set X} {f : X → X} {a : X} (h : IsPeanoSystem S f a) {b : Y} {g : Y → Y}
    {φ₁ φ₂ : X → Y} (h₁ : IsIterationOn S f a b g φ₁) (h₂ : IsIterationOn S f a b g φ₂) :
    ∀ x : X, x ∈ S → φ₁ x = φ₂ x
```

The proof of existence, in outline:

1. The relation is `generatedFrom (a, b) (graph (fun p => (f p.1, g p.2)))`,
   a set of pairs. It is a generated set of the same kind as `S`.
2. Its first components lie in `S`. (Induction on the relation.)
3. Every `x ∈ S` has an output. (Induction on `S`.)
4. Every `x ∈ S` has at most one output. (Induction on `S`, inversion of
   the relation, `start_not_step` and `step_injective`.)
5. A relation that is total on `S` and single-valued gives a function; the
   value outside `S` is `b`.

Step 5 needs `Relation.TotalOn`, which is designed and not written, and a
version of `Relation.exists_graph_eq` for a set. On the whole type, with
`S = Set.univ`, it is `Relation.exists_graph_eq` as it stands.

**Any two Peano systems are isomorphic** (Feferman 3.5). Stated for
triples, as two iterations that are inverse to each other:

```lean
theorem IsPeanoSystem.exists_isomorphism {X : Type u} {Y : Type v}
    {S : Set X} {f : X → X} {a : X} {T : Set Y} {g : Y → Y} {b : Y}
    (hS : IsPeanoSystem S f a) (hT : IsPeanoSystem T g b) :
    ∃ φ : X → Y, ∃ ψ : Y → X,
      IsIterationOn S f a b g φ ∧ IsIterationOn T g b a f ψ ∧
      (∀ x : X, x ∈ S → φ x ∈ T) ∧ (∀ y : Y, y ∈ T → ψ y ∈ S) ∧
      (∀ x : X, x ∈ S → ψ (φ x) = x) ∧ (∀ y : Y, y ∈ T → φ (ψ y) = y)
```

"The natural numbers" is then one fixed Peano system (3.6), the marker
class `NaturalNumbers`.

**Checked in a scratch file on 3 December 2026** (Lean 4.32.1, project
imports only):

- *Proved:* `stepFrom a R` is monotone; the start is generated; one step
  from a generated element is generated; `generatedFrom_induction`; forward
  and backward induction; the start belongs to `S`; `S` is closed under the
  step; induction on a triple; `IsPeanoSystem Set.univ succ
  PeanoSystem.base`; `isIterationOn_unique`; iteration on `Set.univ` is the
  two equations of `recursion`.
- *Typechecked, not proved:* `exists_isIterationOn` and
  `exists_isomorphism`. Their proofs are the outline above and the argument
  of [the iteration data](#the-iteration-data-and-the-function).

**Other set theories.** These statements are about `Aim.Set X`. A ZFC
construction needs an adaptor, which belongs to SET-002. Where elements and
sets are one type, unrestricted comprehension is inconsistent, so the
contract there is separation, and a generated set is taken inside a given
closed set. Nothing in this plan depends on that.

### The iteration data and the function

Theorem 3.4 has two parts. The **data** are a set `S`, an element `c` of it
and a function `G` from `S` to `S`. The **function** is the `F` that the
data determine. In Lean the data are a type `Y`, a starting value `b : Y`
and a step `g : Y → Y`, passed as plain arguments. One predicate names the
relation between the data and the function: `IsIterationOn S f a b g φ`, in
[the triple](#the-triple-carrier-set-step-and-start).

On the class, where `S` is the whole type, it reads:

```lean
φ PeanoSystem.base = b ∧ ∀ n : N, φ (succ n) = g (φ n)
```

This is the statement of `recursion` in
`Aim/PeanoSystem/Theorems/Recursion.lean`, which does not change. An earlier
version of this plan named it `IsIteration a f g`; the letters `a` and `f`
now belong to the triple.

Theorem 3.4 is then two statements: some `φ` is the iteration of `g` from
`b`, and any two such agree. The functions the later stages use are all
iterations. In the table the two middle columns are `b` and `g`.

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
abstract `N`. It may be used only inside the `LeanNat` construction and its
certificate.

### Contract, default model and certificates

Agreed with the user on 3 December 2026.

**The chain.** Three kinds of statement, each proved in one place.

| Step | Statement | Proved | How often |
| --- | --- | --- | --- |
| 1. Construction to contract | this construction satisfies the natural-number contract | in the construction's `Satisfies` folder | once for each construction |
| 2. Contract to algebra and order | whatever satisfies the contract is a total order, a commutative semiring, and so on | from the contract alone | once |
| 3. Contract to itself | any two things that satisfy the contract are isomorphic | from the contract alone | once |

A construction gets the whole of step 2 through its step 1. No law of
arithmetic is proved for a construction. The earlier project `lra-lean` had
a file of laws for each construction, so each law was stated several times.

**What step 1 asks of a construction.** As little as possible:

- the base, the successor and the three Peano axioms;
- its own `≤`, `+` and `*` (later `^`), each with the defining statement the
  contract names for it.

For `+` the defining statements are the two equations of
[the base and addition](#the-base-and-addition). Every other law belongs to
step 2.

**The contract carries the operations.** *Reopened as decision 10 when the
direction became to follow Landau, who defines `+` from the axioms by
Theorem 4, and settled the same day: the contract carries them.* Step 2
cannot state that `+` is
associative unless the contract has a `+`. So the operations are data that
the construction supplies, and the contract adds a statement that pins each
one down. The iteration theorem then shows two things about that statement:
an operation satisfying it exists on every Peano system, and there is only
one.

The reason the construction supplies the operation, and step 2 does not
define it by recursion on every model: a model must have exactly one `+`.
If `+` were defined by `recurse` for every model, Lean's `Nat` would carry
two additions, its own and the recursive one, equal by a theorem and not by
definition. Rewriting would then fail between them.

**One contract, two kinds of fact.** Agreed with the user on 3 December
2026, after decision 10.

- *Since 9 December 2026 the contract is three classes in a chain; see
  [the contract in layers](#the-contract-in-layers). What it asks of a
  model is unchanged.*
  The contract is one class. It holds the Peano system, the operations
  `+` and `*`, and the two equations that define each operation. Nothing
  else is asked of a model.
- The algebra is not a second set of requirements. Each law is one of
  Landau's theorems, proved once from the contract, and it arrives as an
  instance of its adjective. Whoever assumes `[NaturalNumbers N]` has the
  nouns as well, so from the outside there is one requirement.
- The Peano facts and the algebra facts are different in kind, and the
  difference is what happens in a larger number system.

  | Kind | Examples | In the integers, the rationals, the reals |
  | --- | --- | --- |
  | Algebra facts | associative, commutative, identities, distributive, cancellation for `+` | still true |
  | Peano facts | induction, `0` is not a successor, the least-element principle | false |

  So a lemma is stated on the laws it uses and not on the natural numbers.
  It is then already proved for the number systems the natural numbers are
  embedded in.
- No further split is made now. The user's words: it can be split later if
  that is needed.
  *Superseded on 9 December 2026: the contract is split into three layers;
  see [the contract in layers](#the-contract-in-layers). The rest of this
  list stands.*
- Exponentiation is not part of a monoid. It is neither associative nor
  commutative, and `1` is an identity for it on the right only. When it is
  written it joins the contract as a third operation with two equations,
  and its laws relate it to `+` and `*`.

**Three readings of one contract.** Raised by the user on 3 December 2026.
Recorded as context; none of it is planned or authorized.

| Reading | The language is | A law is |
| --- | --- | --- |
| Model theory | data: the symbols `0`, `S`, `+`, `·`, `<` with their arities | a sentence; "the structure satisfies it" is a defined relation |
| Universal algebra | data: operation symbols with arities, and no relations | an equation between terms |
| Flat algebraic | Lean itself | a Lean proposition in a class |

The contract above is the third reading and is the one proofs use. The
other two would each be a certificate built from it, in that direction
only. They are not equivalent to it. First-order Peano arithmetic has
models that are not the natural numbers, so satisfying its sentences does
not give the contract. Universal algebra states only equations, so it
covers "commutative semiring" and not cancellation, injectivity of the
successor or induction; what it adds is that the natural numbers are the
initial algebra for one constant and one unary operation, which is the
iteration theorem. What this asks of the present work is already done:
operations are plain data and each law is its own proposition.

### The contract in layers

Decided by the user on 9 December 2026, after a conversation of 7 to 9
December 2026 whose transcript is
[natural-number-addition-conversation.md](natural-number-addition-conversation.md).
**Applied the same day, by Claude on the user's instruction** ("while you
refactor"); see [applied](#applied-9-december-2026) at the end of this
section. The contract in
[Interface/NaturalNumbers.lean](../Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean)
is the three classes below.

The user's question was why the contract does not read as "Peano, then
addition built on it, then the laws it satisfies". His words for the
outcome: "N extends Addition, in satisfies add cancel", and, on which
layer the contract names, "Just have peano mult."

The addition and the multiplication each become a class of their own, and
the contract extends the multiplication layer:

```lean
/-- A Peano system with its addition. -/
class NaturalNumberAddition (N : Type u) extends PeanoSystem N, Add N where
  add_base : ∀ a : N, a + base = a
  add_succ : ∀ a b : N, a + succ b = succ (a + b)

/-- ... and its multiplication. -/
class NaturalNumberMultiplication (N : Type u)
    extends NaturalNumberAddition N, Mul N where
  mul_base : ∀ a : N, a * base = base
  mul_succ : ∀ a b : N, a * succ b = a * b + a

class NaturalNumbers (N : Type u)
    extends NaturalNumberMultiplication N, LE N, LT N, LEDecidable N where
  le_iff_exists_add : ∀ a b : N, a ≤ b ↔ ∃ d : N, b = a + d
  lt_iff_le_not_le : ∀ a b : N, a < b ↔ a ≤ b ∧ ¬b ≤ a
```

The two verbs, as the conversation settled them:

| Verb | In Lean | The laws are | Example |
| --- | --- | --- | --- |
| extends | `extends` in the class | part of the definition; a construction proves them | `NaturalNumbers` extends `NaturalNumberMultiplication` |
| satisfies | an `instance`, in a `Satisfies` file | theorems, proved once from the contract | `AddCancelCommMonoid N` |

To be a cancellative commutative monoid and to satisfy its six laws are
the same statement. The two verbs differ only in the route: by definition
or by theorem. The natural numbers are one by theorem.

**What stays as it was.**

- A model has one `+`. A construction still gives one `NaturalNumbers`
  instance, and the `Add` inside it is reached through the chain.
- From the outside there is one requirement: `[NaturalNumbers N]` brings
  every layer.
- The layers hold defining equations only. Every law is still a theorem
  and arrives as an instance ("one contract, two kinds of fact" above).
- The construction still supplies `+` and `*` (decision 10).

**What changes.** A theorem can be stated on the layer it uses. Everything
in
[Theorems/Addition.lean](../Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean)
assumes `[NaturalNumberAddition N]`, which shows that associativity,
commutativity and cancellation use nothing about `*` or `≤`.

**The names.** `NaturalNumberAddition` is the user's name, chosen over
`PeanoAddition`: "I would call it like NaturalNumberAddition sort of like
Peano addition or even rational addition." `NaturalNumberMultiplication`
follows the same pattern; the user has not said that name himself. Claude's
note: the class holds `a + base = a`, so it is zero-based, and the counting
numbers cannot use it. Their base equation is `a + 1 = succ a`. The two
systems share only `add_succ`, which would need a class of its own (the
`IsAddSucc` that was not written; see
[where the base sits](#open-decisions)). That class is not part of this
decision.

**Checked in a scratch file on 9 December 2026** (Lean 4.32.1, against the
built project, none of it in the repository): the three classes above; the
`Zero` and `IsAddZero` instances and `zero_add` stated on
`[NaturalNumberAddition N]`; that `zero_add`, `add_succ` and `mul_succ` are
then usable from `[NaturalNumbers N]`; and a certificate for Lean's `Nat`
in the nested shape, with the same fields as today's.

**What applying it touches.** Written before it was applied: the four
equation names appear 28 times in six files under `Aim/` and 6 times in
one validation file. As applied, none of the uses outside the interface
file had to change; see [applied](#applied-9-december-2026).

| File | Uses |
| --- | --- |
| `NaturalNumbers/Interface/NaturalNumbers.lean` | 8 |
| `NaturalNumbers/Theorems/Addition.lean` | 7 |
| `NaturalNumbers/Theorems/Ordering.lean` | 4 |
| `NaturalNumbers/Theorems/LeanNatCast.lean` | 3 |
| `NaturalNumbers/Constructions/LeanNat/Satisfies/NaturalNumbers.lean` | 4 |
| `Aim/MetaLanguage/Nat.lean` | 2 |
| `validation/mathlib/AimMathlibValidation/NaturalNumbers.lean` | 6 |

The Zermelo certificate is a scaffold and uses none of them.

**The four points that were not settled, and what was done.** The first
was settled by the user. The other three were chosen by Claude while
applying the change, each the choice that altered least; each is open to
the user's review and is easy to change.

1. **When it is applied.** Claude recommended waiting until the laws of
   multiplication are stated. *Settled by the user on 9 December 2026:*
   now, while he proves the next statements on relations.
2. **The file of the same name.**
   [Satisfies/NaturalNumberAddition.lean](../Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean)
   holds the general laws said of `addition N`. *As applied:* the file
   keeps its name. The class is declared in `Interface/NaturalNumbers.lean`,
   so Lean sees no clash, and the file's header says that the two are
   different things. A reader can still confuse them; a new name for the
   file is the user's decision.
3. **Where `0`, `1` and the additive laws are declared.** *As applied:* on
   `[NaturalNumberAddition N]`, with `zero_not_succ`, `zero_induction`,
   the six laws of addition, the certificate `AddCancelCommMonoid N` and
   the statements about `addition N`. `IsMulZero` is on
   `[NaturalNumberMultiplication N]`. The order, the cast from Lean's
   `Nat` and Landau's axioms stay on `[NaturalNumbers N]`.
4. **How a proof cites the equations.** *As applied:* the namespace
   `NaturalNumbers` exports the four names, so `NaturalNumbers.add_succ`
   and the bare `add_succ` inside that namespace mean
   `NaturalNumberAddition.add_succ`. The theorems keep their names
   (`NaturalNumbers.add_comm`); only what they assume is weaker.

**Not decided, and not planned: the same pattern for other number
systems.** The conversation compared `a/b + c/d = (ad + bc)/(bd)` to
`add_succ`. Claude's view, not a decision: the comparison holds for a
construction, where a rational is a pair of integers and the formula
defines `+`. It does not hold for a contract. An abstract system of
rational numbers has no fraction among its primitives, so its contract
states the laws and the formula is a theorem. For the natural numbers the
defining equations can sit in the contract because the contract's own
primitives, the base and the successor, reach every element.

#### Applied, 9 December 2026

Changed: the three classes and the export in
[Interface/NaturalNumbers.lean](../Aim/NumberSystems/NaturalNumbers/Interface/NaturalNumbers.lean);
the class each statement assumes in
[Theorems/Addition.lean](../Aim/NumberSystems/NaturalNumbers/Theorems/Addition.lean),
[Satisfies/AddCancelCommMonoid.lean](../Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
and
[Satisfies/NaturalNumberAddition.lean](../Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean);
and the header of each of those files. No proof was changed. Not changed
at all: the `LeanNat` certificate, which still writes its fields in one
list; `Theorems/Ordering.lean`; `Theorems/LeanNatCast.lean`;
`Aim/MetaLanguage/Nat.lean`; and the validation file.

Evidence: `lake build` at the root passes (199 jobs); each of the 13
files under `tests/` compiles; `python scripts/check_conventions.py` and
`python scripts/build_notation.py --check` pass; `#print axioms
Aim.NaturalNumbers.add_comm` shows no axioms; `python
scripts/proof_status.py` counts `NumberSystems` at 61 of 61 with no hole,
as before.

Not verified: the validation package. `lake build` there fails on the
import line of `AimMathlibValidation/NaturalNumbers.lean` with "`pushAttr`
has already been used", the failure recorded under SET-001 on 7 December
2026, so neither natural-number validation file was compiled against the
new classes. In its place, the four qualified names that file cites
(`Aim.NaturalNumbers.add_base`, `add_succ`, `mul_base`, `mul_succ`) were
checked on `Aim.LeanNat` in a scratch file without Mathlib, with
`add_comm` and `AddCancelCommMonoid N` from `[NaturalNumbers N]` and from
`[NaturalNumberAddition N]` alone.

#### A fourth layer: exponentiation, 10 December 2026

On the user's instruction ("write the Exponentiation and cert for
NaturalNumbers"), after "We could work it in N tomorrow and give it back
quickly and replace with our own. NaturalNumbers/Exponentiation." The
layer follows what this file already said of `^`: it joins the contract
with two equations, and the construction supplies it. That it is a class
in the chain, between the multiplication and the order, is Claude's
reading of "cert for NaturalNumbers"; the user did not name the class or
its place.

```lean
class NaturalNumberExponentiation (N : Type u)
    extends NaturalNumberMultiplication N, Pow N N where
  pow_base : ∀ a : N, a ^ base = succ base
  pow_succ : ∀ a b : N, a ^ succ b = a ^ b * a

class NaturalNumbers (N : Type u)
    extends NaturalNumberExponentiation N, LE N, LT N, LEDecidable N where
  ...
```

- `pow_base` is written with `succ base` because `1` is declared after
  the class. `NaturalNumbers.pow_zero` restates it as `a ^ 0 = 1`.
- The step multiplies on the right, `a ^ b * a`, as `mul_succ` adds on the
  right.
- The certificate is the construction's. `LeanNat` hands `^` to `Nat.pow`
  and both equations hold by `rfl`. There is no certificate from the
  contract to an algebraic structure: `^` is no part of a monoid or a
  semiring.
- Seven statements are in
  [Theorems/Exponentiation.lean](../Aim/NumberSystems/NaturalNumbers/Theorems/Exponentiation.lean),
  each on `[NaturalNumberExponentiation N]`, with the proofs open:
  `pow_one`, `one_pow`, `zero_pow_succ`, `pow_add`, `mul_pow`, `pow_mul`,
  `pow_two`.
- The order now sits above `^` in the chain and uses nothing of it. A
  theorem about the order alone still assumes `[NaturalNumbers N]`, as
  before.

**A second power beside it.** `Aim/Borrowed/Power.lean` gives `x ^ n` with
`n` in Lean's `Nat` for any type with a `1` and a `*`, a system of natural
numbers included. A literal exponent is read as Lean's `Nat`, so for
`a : N` the expression `a ^ 2` is the borrowed power and `a ^ (2 : N)` is
the contract's. That the two agree, `a ^ (↑n : N) = a ^ n`, was proved in
a scratch file and is in no file.

**Not written.** The power `x ^ n` of an element `x` of a field with
`n : N`, which needs `recurse`; the existence and uniqueness of `^` from
the iteration theorem; the certificate for `Zermelo`, which has no
declaration yet.

**Named constants in a construction.** Raised by the user on 4 December
2026. A construction names its distinguished element and its operations
as its own constants, and the certificate hands those names to the
contract. Today the `LeanNat` certificate writes `base := Nat.zero`,
`succ := Nat.succ`, `add := Nat.add` and `mul := Nat.mul` directly. With
named constants the construction file would hold, for example,
`LeanNat.zero`, `LeanNat.succ`, `LeanNat.add` and `LeanNat.mul`, and the
certificate would read `base := LeanNat.zero`. Recommended, with those
names: a constant is named for what it is in the construction, and the
certificate says which field of the contract it fills. For an inductive
construction of the counting numbers the constructors `one` and `succ`
are already such constants.

*Checked in a scratch file:* on a copy of `LeanNat` with the four
constants, the user's seven proofs of the certificate pass unchanged. The
goals then show the construction's names, for example
`LeanNat.zero ≠ n.succ`. Not applied to the repository.

**What is data and what is determined.** Asked by the user on 4 December
2026: is `1` needed as a constant, and does the successor determine the
base?

- The successor determines everything else. The base is the one element
  that is not a successor: if induction holds from `a` and `b` is not a
  successor, then `a = b` (*checked in a scratch file*). `+` and `*` are
  determined by Landau's Theorems 4 and 28. `1` on the natural numbers is
  `succ 0`.
- The base, `+` and `*` are still fields, of `PeanoSystem` and of the
  contract, so that they are named and compute. Defining the base from
  the successor would need "the element that is not a successor", which
  does not compute, and the axioms would have to say that there is
  exactly one. That they were the only possible choice is a theorem in
  each case.
- `1` on the natural numbers is not a field and not a constant of a
  construction. Recommended: one `One` instance on the contract, `succ 0`,
  for every construction at once, with `a * 1 = a` a theorem (*checked in
  a scratch file* from `mul_succ`, `mul_base` and `0 + a = a`). A
  construction that supplied its own `1` would also have to prove
  `1 = succ 0`. Not written. On the counting numbers `1` is the base, and
  `a * 1 = a` is the contract's `mul_base`.
- Two levels, then. The role is a field: `PeanoSystem.base`. The thing
  that fills it is a constant of the construction: `LeanNat.zero`.
- The identity also determines the base, as the user added. On the
  natural numbers an element `e` with `a + e = a` for every `a` is `0`.
  On the counting numbers an element `e` with `a * e = a` for every `a`
  is `1` (*both checked in a scratch file*). This is the one difference
  between the two contracts in a sentence: the natural numbers are the
  Peano system whose base is the identity for `+`, and the counting
  numbers are the Peano system whose base is the identity for `*`. It is
  a theorem and not the definition, because `+` and `*` are pinned down
  by equations that mention the base.
- What would be a different design, and is not taken: the operations as
  the data and the successor derived, that is `0`, `1`, `+` and `*` with
  `succ x` defined as `x + 1`. It describes the same numbers. It is not
  Landau's order, which starts from the successor, and it is the form a
  model-theory layer would later state as a certificate about the
  contract.
- Nothing above asks for a change to a file that exists. A `One` instance
  on the natural-number contract is an addition, and each uniqueness
  statement is a new theorem.
- *Decided by the user, later on 4 December 2026:* no `1` on the natural
  numbers. A distinguished element is a base and nothing else, and there
  are two bases: `0` for the natural numbers and `1` for the counting
  numbers. The `One` instance recommended above is not written. Where a
  statement about the natural numbers needs the successor of the base, it
  writes `succ 0`.
  *Reversed by the user later the same day,* once it was checked that no
  numeral above `0` can be written without it: the instance is in the
  contract file; see
  [writing with Lean's notation](#writing-with-leans-notation-numerals-and-the-order).
  The bases are still `0` and `1` and nothing else is a base.

This is the model-theory reading in small. A structure is a carrier with
an interpretation of each symbol of the language; the named constants are
that interpretation, one constant for each symbol. The user would like,
eventually, to build the number systems that way, as he had planned in
`lra-lean`: a language with `+`, `·`, `0` and `1`, and each construction
a structure for it. Recorded as context; it belongs to LOGIC-001 and is
not planned here. Two facts it will meet. With `0`, `1` and `+` in the
language the successor is not a symbol: it is `x + 1`. And Landau's
Axiom 5 speaks of every set, so it is a second-order sentence; the
first-order induction scheme has models that are not the natural numbers,
as the paragraph above says.

**The default model.** One fixed type is the natural numbers for every
subject that does not need to be generic. It is `LeanNat`, which is Lean's
`Nat` inside. This is Feferman's convention 3.6: fix one Peano system and
call it the natural numbers. It is the pattern `Aim.Set` already follows.

| | `Aim.Set` today | The default natural numbers |
| --- | --- | --- |
| Inside | `def Set X := X → Prop` | `def LeanNat := Nat` |
| Outside | membership, `Set.ext`, set-builder | base, `succ`, the Peano axioms, the operations with their defining statements |
| May use the inside | `Constructions/TypedSet/TypedSet.lean` only | the `LeanNat` construction and its certificate only |
| Everyone else | imports the interface, cites its lemmas | the same |

- It stays a `def`, as `Set` is, and not an `abbrev`. Instance search does
  not see through a `def`, so `Nat`'s numerals, `+`, `≤` and decidable
  equality do not arrive by themselves. The construction supplies each one
  by handing it to `Nat`.
- A `def` is not a hard seal: a proof can unfold it and use a lemma about
  `Nat`. The rule is kept as it is for sets, by convention, and a rule in
  `scripts/check_conventions.py` can enforce it.
- The certificate is what makes it the default: the proof that `Nat`
  satisfies the contract. The isomorphism theorem is the justification:
  any other model is the same up to one relabelling, so nothing is lost by
  fixing this one.
- Its name outside is open. Today it is `LeanNat`.

**Prove on the contract, compute on the default.** Theorems are proved for
any `[NaturalNumbers N]` and apply to the default model through its
instance. A function defined with `recurse` on an abstract `N` does not
compute, because `recurse` comes from an existence proof. So the
construction also exports a computable iteration, defined by Lean's own
recursion on `Nat`, with its two equations, and proves that it is equal to
`recurse`. Consumers that must compute use that one.

Lean does not carry a theorem or a definition across an isomorphism by
itself. What stands in for that:

| Wanted | How |
| --- | --- |
| A theorem proved on the contract, used at the default model | instance resolution |
| A numeral such as `5` in an abstract `N` | an `OfNat` instance through the map from `Nat` |
| A computation in an abstract `N` | lemmas that the map respects `succ`, `+` and `*`; rewrite to the default, then `rfl` |

Written on 6 December 2026. The map from Lean's `Nat` is `leanNatCast` in
`Aim/Algebra/Numerals.lean`, for any type with `0`, `1` and `+`; Lean
inserts it by itself and shows it as `↑n`. The lemmas for a system of
natural numbers, and the inverse `toLeanNat`, are in
`Aim/NumberSystems/NaturalNumbers/Theorems/LeanNatCast.lean`. Literals
are not read through this map: a literal keeps the meaning given in
`Numerals.lean`, and `numeral_eq_leanNatCast` says that the two agree.

**Other constructions.** Von Neumann's and Zermelo's natural numbers are
sets inside a universe of sets, not types, and the typed set cannot build
them: there a set and its elements have different types. They wait for
SET-002. Each will come through an adapter that proves
`IsPeanoSystem S f a` for its own carrier set; the isomorphism theorem
carries the rest. Nothing is designed for them here.

**The metalanguage.** Logic's own bookkeeping (arities, variable indices,
lengths) uses Lean's `Nat` directly, and
`Aim/MetaLanguage/MetaLanguageAggregator.lean` says there is no `MetaNat`.
On 3 December 2026 the user asked for an alias, to match `MetaSet` and
`MetaTuple`. It would be an `abbrev`, so that everything about `Nat`
carries over. It is a different name from the default model: one is the
metalanguage's counting, the other is the mathematical object. The bridge
between them that LOGIC-001 expects is then the identity. Not written; it
belongs to LOGIC-001.

Superseded on 6 December 2026. The user asked for `MetaNat` as a number
written as text. It is an `abbrev` for `MetaList Stroke`, a text of
strokes, in `Aim/MetaLanguage/Nat.lean`: `+` joins two texts, `*` puts a
text in place of each stroke, `sub?` cuts a text off the front, and `≤` is
"begins". `toNat` and `ofNat` go to and from Lean's `Nat`, so the bridge is
no longer the identity; the statements that it respects the successor,
`+`, `*` and `≤` are learner stubs in that file. Logic's bookkeeping still
uses Lean's `Nat`, and whether it moves to `MetaNat` is not decided.

### Order before addition

**Not the route taken.** Later on 3 December 2026 the user chose to follow
Landau, who defines the order from `+`; see
[following Landau](#following-landau). This section is kept because its
statements were proved in a scratch file and one of them is wanted later:
that this order and Landau's are the same.

The direction as first given by the user on 3 December 2026: order and well
order first, then `+`, `*` and `^`. The proofs are by induction in the manner of Landau,
but the order of topics is not his: Landau defines the order from `+`. The
order-first route is the one usually attributed to Dedekind. Neither
attribution was checked against a page for this plan, and Feferman §3.3
has not been read.

The order is defined from the successor alone, with the generated set of
[the triple](#the-triple-carrier-set-step-and-start):

```lean
/-- `n` is reached from `m` by the successor. -/
def le {N : Type u} [PeanoSystem N] (m n : N) : Prop :=
  n ∈ generatedFrom m (graph succ)
```

It does not mention the base, so it is stated on `PeanoSystem`. As with
`+`, the contract carries `≤` and names this as its defining statement, and
a construction supplies its own decidable `≤`.

The statements, in the order they are proved. Every proof is an induction.

| Statement | Uses |
| --- | --- |
| `n ≤ n` | the start is generated |
| `m ≤ n → m ≤ succ n` | one step |
| `m ≤ n → n ≤ k → m ≤ k` | induction along the second |
| `base ≤ n` | induction on `n` |
| `m ≤ n → succ m ≤ succ n` | induction along `m ≤ n` |
| `succ m ≤ k → ∃ n, k = succ n ∧ m ≤ n` | induction along `succ m ≤ k` |
| `succ m ≤ succ n → m ≤ n` | the line above, `succ_injective` |
| `¬ succ n ≤ n` | induction on `n`, `base_not_succ` |
| `m ≤ n → n = m ∨ succ m ≤ n` | induction along `m ≤ n` |
| `m ≤ n → n ≤ m → m = n` | the two lines above |
| `m ≤ n ∨ n ≤ m` | induction on `n` |

*Checked 3 December 2026:* all eleven were proved in a scratch file from
the Peano axioms and the generated-set theorems, with no addition.

Then, not yet checked beyond their statements:

- `<`, strong induction and the least-element principle (well order).
- Backward reach is the same order:
  `k ∈ generatedFrom n (graph succ).inverse ↔ k ≤ n`.
- The certificate that the order is a `TotalOrder`
  (`Aim/OrderTheory/Orders/TotalOrder.lean`).

Order and arithmetic are two branches from the Peano axioms. Neither is
needed for the other.

| Branch | Needs | Gives |
| --- | --- | --- |
| Order | generated sets, induction | strong induction, well order, backward induction, initial segments for counting |
| `+`, `*`, `^` | the iteration theorem for existence; induction for the laws | the laws of arithmetic |
| Bridge | both | `m ≤ n ↔ ∃ k, n = m + k`; `+` and `*` respect the order |

The cost of this route is that antisymmetry and totality take the four
lemmas above them, where the route through `+` gets them from
cancellation. The gain is that order, well order and counting do not wait
for arithmetic.

### Compared with Learning Real Analysis

Checked on 16 December 2026, at the user's request, against the Peano
chapter of `lra-volume-ii` (local checkout `a5ca802`; the one Peano file
changed upstream differs only in `≠` written as `!=`) and the Peano files
of `lra-lean` (`1ad9f63`, the same as GitHub).

| | Volume II | `lra-lean` | Here |
| --- | --- | --- | --- |
| Shape | triple `(P, S, 1)` of sets | bundled record `PeanoSystem Element SetObject`, passed as a value | class `PeanoSystem N`; triple `IsPeanoSystem S f a` |
| Carrier | a set; `1 ∈ P` and closure are axioms P1, P2 | the whole type | the whole type (class) or a set in a type (triple) |
| Induction | for a subset (P5) | for a value of an abstract set type; `FullPredicateInduction` is a separate hypothesis on recursion and categoricity | for a property (class); from `generated` (triple) |
| Existence | an axiom, `ax:peano-system-existence` | no statement; a Landau witness from six Lean `axiom`s, a von Neumann witness on axiomatic ZFC with its Peano proofs open | a theorem, no axiom |
| Successor and predecessor group | 8 statements | 12 statements | 8 stubs, `Theorems/Successor.lean` |
| Strong induction | for a relation `<` with two hypotheses | stated, but the step hypothesis is vacuous | none on a Peano system (stage 1b) |
| Iteration (3.4) | existence and uniqueness by a minimal relation | the same, 14 statements | `recursion`, existence only; uniqueness is a comment |
| Index-dependent step (3.4′) | yes | yes | not written (stage 3) |
| Isomorphism (3.5) | unique bijection | two inverse maps | not written (stage 3) |
| Model-theoretic form | a figure | signature, Henkin theory, `PeanoModel` | none |
| Generated set from a start along a step | none | none | `generatedFrom` |
| Proofs | all 24 proof files are TODO | all 37 Peano theorems are `sorry` | see `python scripts/proof_status.py` |

Not taken from `lra-lean`: the abstract set type as a parameter of the
structure, Lean `axiom`s for a construction, and the binary iterator (the
contract carries `+` and `*`). `StrongInductionOnPeanoSystem` there is not
to be ported as written: its inner hypothesis concludes
`predecessor ∈ subset` from `predecessor ∈ subset`.

Two deltas are left open and are not commitments: a theorem that Volume
II's five clauses P1 to P5 are equivalent to `IsPeanoSystem S f a`, and
uniqueness of `recursion` as a stated theorem.

### Is the Peano system well defined

Four checks, in this order.

1. **The statement matches 3.1.** The one difference is that condition
   (iii) is stated here for a predicate and by Feferman for a subset. Stage
   0 adds the set form as a lemma (*checked*).
2. **One exists.** Feferman assumes it as Axiom 3.2. Here it is not an
   axiom (settled with the user on 16 December 2026). The class
   `PeanoSystem N` is the statement to be satisfied, and a construction
   satisfies it by its certificate.
   `PeanoSystem.exists_of_instance`, in
   `Aim/PeanoSystem/Theorems/Existence.lean`, turns any certificate into
   the statement of 3.2. `LeanNat.exists_peanoSystem`, beside the `LeanNat`
   certificate, is the proved case; `#print axioms` reports only `propext`
   for it. The certificate itself is the triple: `IsPeanoSystem S f a`,
   which for `LeanNat` is `LeanNat.isPeanoSystem` on
   `(Set.univ, Nat.succ, Nat.zero)`, with `LeanNat.exists_isPeanoSystem`
   as Feferman's statement. Those two rest on the stub
   `PeanoSystem.isPeanoSystem`. A set-based construction proves its certificate from the axiom
   of infinity of its set theory; see
   [numerals as sets](#numerals-as-sets-for-the-counting-numbers).
3. **The three conditions are independent.** Three small types under
   `tests/`, each satisfying two conditions and failing the third, as on
   Feferman pp. 65–66.
4. **It is unique up to isomorphism.** Theorem 3.5, in stage 3, stated for
   triples as `IsPeanoSystem.exists_isomorphism`.

### Stages

Each stage is definitions, then statements, then proofs. The next stage
starts when every statement it depends on is proved.

| Stage | Content | Needs |
| --- | --- | --- |
| 0. The definition is sound | The `LeanNat` certificate proved; layer A (`generatedFrom`, forward and backward induction); layer B (`IsPeanoSystem`, its three theorems, the class as a triple); the three non-examples | `Aim/Induction/GeneratedSet.lean` (proved); `Graph.inverse` |
| 1. Induction and the successor | 3.3 (`eq_base_or_succ`, with uniqueness); `succ n ≠ n`; a successor is not the base | induction |
| 1b. Order and well order | Landau §3 at base `0`: Definitions 2–5 and Theorems 10–27, ending with the least-element principle; then strong induction and the `TotalOrder` certificate | stage 6 |
| 2. Iteration | `IsIterationOn`; 3.4 existence and uniqueness on a triple; `recursion` and `recurse` as the case of the whole type | stage 0; `Aim/Relations/Functions/Theorems/Graph.lean` proved; `Relation.TotalOn` (decision 6) |
| 3. What iteration gives | 3.5 isomorphism of triples; 3.4′ recursion whose step sees the index; a note that 3.7 needs no theorem | stage 2 |
| 4. Algebraic underpinnings | The one-sided laws (adjectives) and the bundles (nouns) that stages 6 and 8 will certify (below) | nothing from stages 0–3 |
| 5. The base | `NaturalNumbers` (present) gains a `Zero` instance. No one-based marker class: Landau's system is a certificate (stage 7) | stage 0 |
| 6. Additive arithmetic | Landau §2 at base `0`: Theorem 4 and Definition 1, Theorems 5–9, with the counterexample for Theorem 7 and the added identity lemmas | stages 1 and 5 |
| 7. Landau's own system | The certificate that the nonzero elements are a Peano system starting at `1`; his theorems in his form where wanted | stages 6, 1b and 8; the carrier-set triple |
| 8. Multiplication | Landau §4 at base `0`: Theorem 28 and Definition 6, Theorems 29–36, with the counterexamples; then the commutative semiring certificate | stages 6 and 1b |
| 9. Exponentiation | Deferred; not in Landau's Chapter I | stage 8 |

Stage 1b was added on 3 December 2026 and took the order out of stage 6.
It keeps the other stage numbers as they were, because other files cite
them. The stage numbers are labels and no longer the order of work. The
order of work is [the Landau track](#following-landau): stages 0 and 5,
then 1, 6, 1b and 8. Stages 2, 3, 7 and 9 come after Chapter I or beside
it.

Notes on the order.

- Layers A and B of stage 0 depend only on proved theorems, so they do not
  wait for `Aim/Relations/Functions/Theorems/Graph.lean`. Stage 2 does. Neither is
  needed by the Landau track.
- The default model is usable once stage 0 has its certificate: the three
  Peano proofs for `LeanNat`. Each later stage adds one operation to the
  contract and one defining statement to the certificate.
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

Agreed with the user on 3 December 2026: the algebra is adjectives and
nouns applied to a type, as `Aim/Algebra/Structures/Field.lean` already
says of `Field`.

- An **adjective** is one law on one side, as one `Prop` class:
  `IsAddAssoc N`, `IsZeroAdd N`. Left and right are separate classes. The
  two-sided law is having both; it is not a third class to prove.
  (Revised by the user on 16 December 2026: a noun names the two-sided
  law. `IsCancellable` is a class that extends `IsAddLeftCancel` and
  `IsAddRightCancel` and has no field of its own, so there is still
  nothing to prove for it. `AddCancelCommMonoid` extends it. The same
  day: `IsAddIdentity` and `IsMulIdentity`, which `AddMonoid` and
  `Monoid` extend; and `IsAddInverse`, `IsMulInverse` (`AddGroup`,
  `Group`), `IsMulAbsorbing` and `IsDistrib` (`CommSemiring`). Every
  pair now has its two-sided class. `Field` keeps its one-sided list.)
- A **noun** is a named bundle of adjectives: commutative monoid,
  commutative semiring, field. The nouns build up to the complete ordered
  field. Only the ones the natural numbers need are written now.
- No lemma assumes a law it does not use. So a lemma is proved once for
  the natural numbers, for a field and for everything between.
- The natural numbers **earn** their nouns. `NaturalNumbers` does not
  extend "commutative semiring"; that is a certificate proved from the
  contract (step 2 of the chain). A field is the opposite: its adjectives
  are its axioms.
- "A left law and commutativity give the right law" is one general
  theorem. Today it is proved separately for `add_zero`, `neg_add_cancel` and
  `add_mul`.

Splitting by side records which laws a system is given and which it
proves. For the zero-based natural numbers:

| Law | Natural numbers | Field | Class today |
| --- | --- | --- | --- |
| `a + 0 = a` | defining equation | theorem, from commutativity | `IsAddZero` |
| `0 + a = a` | theorem, by induction | axiom | `IsZeroAdd` |
| `+` associative, commutative | theorems | axioms | present |
| cancellation for `+`, left and right | theorems | theorems, from inverses | `IsAddLeftCancel`, `IsAddRightCancel` |
| `a * 0 = 0` | defining equation | theorem | `IsMulZero` |
| `0 * a = 0` | theorem | theorem | `IsZeroMul` |
| `a * 1 = a` | theorem | theorem, from commutativity | `IsMulOne` |
| `1 * a = a` | theorem | axiom | `IsOneMul` |
| `a * (b + c) = a * b + a * c` | theorem | axiom | `IsMulAdd` |
| `(a + b) * c = a * c + b * c` | theorem | theorem, from commutativity | `IsAddMul` |

Each law exists once for `+` and once for `*`. The
[operations design](relations-functions-maps.md#operations) states each
law once for any operation, with these classes as its instances. That is
not taken up until the duplication costs something.

**Written on 3 December 2026.** The seven classes marked in the table
above are in `Aim/Algebra/Laws/Operation.lean`. The bundles are in
`Aim/Algebra/Structures/Monoid.lean` (`AddSemigroup`, `AddMonoid`,
`AddCommMonoid`, `AddCancelCommMonoid`, `Semigroup`, `Monoid`,
`CommMonoid`) and `Aim/Algebra/Structures/Semiring.lean` (`CommSemiring`).
Each is written twice, for `+` and for `*`, because the laws are stated at
a notation.

A field has every one of the new laws. The lemmas that already proved them
(`add_zero`, `mul_one`, `add_mul`, `add_left_cancel`, `add_right_cancel`,
`mul_zero`, `zero_mul`) are unchanged, and each is now followed by an
instance of the law's class. `tests/Algebra.lean` checks that the bundles
can be inhabited and that a field satisfies `CommSemiring` and
`AddCancelCommMonoid` with nothing filled in by hand.

Not written: the certificates that the natural numbers satisfy these
bundles. They belong to stages 6 and 8. Also not done: the existing lemmas
still assume the laws a field is given. `zero_unique`, for example, assumes
a left identity and commutativity where a right identity alone would do.
The flashcard deck teaches those hypotheses and proofs, so they were left
as they are.

The laws that `Aim/Algebra/Laws/Operation.lean` lacked and stage 6 needs:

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

*Written differently on 3 December 2026.* There is no `IsAddSucc` class.
The equation is the field `add_succ` of the contract `NaturalNumbers`,
beside `add_base`, `mul_base` and `mul_succ`. A separate class was for
sharing the equation between a zero-based and a one-based system. Landau's
one-based system is now a certificate on the nonzero elements and has no
class of its own, so nothing shares it.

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
`rfl`. Why the construction supplies it, and the contract does not define
it by recursion, is in
[contract, default model and certificates](#contract-default-model-and-certificates).

*Checked:* `NaturalNumbers` supplies the numeral `0` through `OfNat` only.
The general laws are stated with `[Zero X]`, so stage 5 adds a `Zero`
instance; the two zeros agree by `rfl`.

### Open decisions

Each has a recommendation. Decisions 1, 2, 3, 4, 5, 7, 8, 9 and 10 were
settled with the user on 3 December 2026. Decision 6 is open.

1. **Where the choice of base sits.** Recommended: `IsAddSucc` on
   `PeanoSystem`, the base equation on the marker, the laws proved for the
   zero-based system first (stage 6), and the one-based system derived from
   it (stage 7). Alternative: prove each law twice, once for each base.
   *Note, 3 December 2026:* the user said that when the proofs are done
   "we will start at distinguished element". Read here as the
   recommendation: base `0` first, the other base after.
   *Recorded later on 3 December 2026* as settled the other way, base `1`
   first, on the reading that following Landau implied it.
   *Settled by the user, later again the same day:* base `0`. The chapter
   is formalized for the zero-based system, and Landau's system is its
   nonzero part; see [base 0](#base-0-what-changes-in-landaus-chapter).
   `IsAddSucc` stays on `PeanoSystem`; the base equation is `x + 0 = x`,
   the right-identity adjective.
   *Changed by the user on 4 December 2026:* Landau's chapter is
   formalized at base `1` on a system of its own, `W`, and the zero-based
   system is kept beside it; see
   [Landau on his own one-based system](#landau-on-his-own-one-based-system).
2. **How the iteration data are abstracted.** Recommended: the predicate
   `IsIteration a f g` with plain arguments. Alternative: a structure for
   a type with an element and a function to itself, with homomorphisms
   between such structures; `PeanoSystem` would extend it. It reads closer
   to Feferman's "system" and costs a bundle for each use.
   *Settled 3 December 2026:* neither as written. The user asked for a
   triple of carrier set, step and start, so that induction is not tied to
   the successor. It is taken unbundled, as three plain arguments:
   `IsPeanoSystem S f a` for the system and `IsIterationOn S f a b g φ` for
   the function. No bundle is built for a use. See
   [the triple](#the-triple-carrier-set-step-and-start).
3. **What the proof of 3.4 is written with.** Recommended: a two-place
   predicate `N → X → Prop` for Feferman's relation `W`, so the proof does
   not wait for `Aim/Relations`. Alternative: wait for stages 0 to 2 of
   SET-001 and use `Relation` and `IsFunctionGraph`; the last step of the
   proof is then the bridge from a function graph to a function.
   *Revised 1 December 2026:* `Aim/Relations` now exists, and the route in
   IND-001 (root `TODO.md`) takes the alternative: the relation is the set
   of pairs generated by one step, in the sense of
   `Aim/Induction/GeneratedSet.lean`, and Feferman's (6) and (8) are cases
   of its inversion theorem.
   *Settled 3 December 2026* with the triple: the relation is
   `generatedFrom (a, b)` along the step on pairs, a generated set of the
   same kind as the carrier set. The predicate route is not taken. The
   earlier project `lra-lean` took it; its closure and uniqueness
   statements were written for the one relation and none was proved.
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
   *Note, 3 December 2026:* the triple supplies the carrier set. The
   positive part is the statement `IsPeanoSystem {n | n ≠ 0} succ (succ 0)`
   (not typechecked).
   *Settled 3 December 2026:* the positive part, and as one certificate,
   not a second development. The user confirmed that Landau's system is a
   certificate on the nonzero elements and that his theorems are not
   proved again. The shift is not used. It is stage 7 and comes after the
   chapter. The marker's name is still open.
   *Changed by the user on 4 December 2026:* the one-based system is a
   development of its own, `W`, on which Landau's theorems are proved. The
   positive part becomes a later theorem relating the two systems.
5. **Categoricity moves into scope.** Recommended: state 3.5 as a pair of
   homomorphisms that are inverse to each other, which needs no vocabulary
   from `Aim/Relations/Functions`.
   *Settled 3 December 2026:* in scope, in that form, for triples
   (`IsPeanoSystem.exists_isomorphism`). The user asked for the statement
   with its proof left open.
6. **Where the iteration theorem is proved first** (added 3 December 2026).
   Recommended: for a carrier set, as in
   [the triple](#the-triple-carrier-set-step-and-start), so that it is
   proved once and the class is the case `S = Set.univ`. It costs
   `Relation.TotalOn` and one more graph theorem, and the hypotheses
   `x ∈ S` stay inside that one file. Alternative: prove it for the whole
   type first, with `Relation.exists_graph_eq` as it stands, and add the
   carrier-set form when a second triple needs it. The design above is
   written for the recommendation. Not settled. A point for the
   recommendation: the set-based constructions are carrier sets, so their
   adapters need the carrier-set form.
7. **Order before addition** (added 3 December 2026). First settled as:
   order and well order, then `+`, `*`, `^`, with the order defined from
   the successor as in [order before addition](#order-before-addition).
   *Reversed later the same day* by decision 9: the order is Landau's,
   defined from `+` after addition. The successor-based order is kept as a
   checked alternative.
8. **The default model** (added 3 December 2026). *Settled:* the user
   asked that the contract's default implementation be Lean's `Nat`, seen
   from outside only through the contract. It is `LeanNat`, kept as a
   `def`, with the rule that only its construction may use `Nat`, as in
   [contract, default model and certificates](#contract-default-model-and-certificates).
   Open inside it: the name the default has outside, and whether the
   conventions checker enforces the rule.
9. **Follow Landau** (added 3 December 2026). *Settled:* the user asked
   that the natural-number work formalize Landau's Chapter I as closely as
   possible: his order of topics, his numbering, his base and his proofs.
   See [following Landau](#following-landau). It reverses decision 7 and
   reopens one point of decision 8 as decision 10. One departure, decided
   by the user the same day: the base is `0`, not his `1`. His statements
   are kept under his numbers; the seven that need it gain a nonzero
   hypothesis, each with a counterexample showing the hypothesis is
   needed.
10. **How Landau's Definition 1 is realised** (added 3 December 2026).
    Landau defines `+` from the axioms alone, by Theorem 4.
    - Faithful: `+` is defined on every model from Theorem 4, by choosing
      the function that the theorem shows to be unique. Every Peano system
      then has `+` with no further data, and a model has one `+` as long
      as it takes none from Lean. The cost: that `+` does not compute, so
      the default model computes through a lemma that its `+` agrees with
      `Nat`'s. AGENTS.md says a construction supplies `+` and `*`; this
      would be an exception for the natural numbers.
    - Contract: the contract carries `+` with Landau's two equations, the
      construction supplies it, and Theorem 4 is proved as he proves it
      but reads as "such a `+` exists and is unique". The default model
      computes. The cost: Definition 1 is no longer a definition.

    Theorems 5 to 36 and their proofs are the same either way. First
    recommended: the faithful form, since the direction is to formalize
    the book.

    *Settled by the user on 3 December 2026:* the contract form, for `+`
    and for `·`. The construction supplies the operation, and two equations
    pin it down: `a + 0 = a`, which is the general law `IsAddZero`, and
    `m + succ n = succ (m + n)`, the class `IsAddSucc`. Theorem 4 is kept
    as a theorem in two parts. Uniqueness: any `g` satisfying the two
    equations equals `+`. Existence: every Peano system has such an
    operation, by Landau's proof. So Definition 1 is not a definition here,
    his theorem and its proof are kept, `+` computes on the default model,
    and the AGENTS.md rule that a construction supplies `+` has no
    exception. The recommendation changed after the sketch below.

    *Checked in a scratch file, on an abstract `PeanoSystem` with `0` the
    base:* from the two equations alone, the uniqueness half of Theorem 4,
    `0 + n = n`, `succ m + n = succ (m + n)`, Theorems 5, 6 and 8,
    Theorem 7 with `x ≠ 0` and its counterexample, and `a + b ≠ 0` when
    `b ≠ 0`. With those five laws as instances, `AddCancelCommMonoid N`
    holds with nothing filled in by hand. On Lean's `Nat` with `Nat.add`
    both equations hold by `rfl`. None of this is in the repository.

### Files

Proposed, and settled only when each stage is written.

```text
Aim/Relations/Relation/Interface/Relation.lean           gains inverse (present)
Aim/Induction/GeneratedFrom.lean                layer A: stepFrom, generatedFrom (present)
Aim/PeanoSystem/Interface/PeanoSystem.lean      the class (present)
Aim/PeanoSystem/Interface/IsPeanoSystem.lean    layer B: the triple (present)
Aim/PeanoSystem/Interface/Iteration.lean        IsIterationOn
Aim/PeanoSystem/Theorems/IsPeanoSystem.lean     the triple's theorems; the class as a triple (present)
Aim/PeanoSystem/Theorems/Existence.lean         3.2 from a certificate (present)
Aim/PeanoSystem/Theorems/Successor.lean         stage 1 (present, eight stubs)
Aim/PeanoSystem/Interface/Order.lean            stage 1b: the order from the successor
Aim/PeanoSystem/Theorems/Order.lean             stage 1b: total order, well order
Aim/PeanoSystem/Theorems/Iteration.lean         3.4 on a triple
Aim/PeanoSystem/Theorems/Recursion.lean         recursion and recurse (present)
Aim/PeanoSystem/Theorems/Isomorphism.lean       3.5
Aim/PeanoSystem/Theorems/IndexedRecursion.lean  3.4′
(not needed)                                    IsAddSucc: add_succ is a field of the contract
Aim/NumberSystems/NaturalNumbers/Theorems/      the Landau track, one file for each of his sections:
                                                Axioms (present; Theorems 1–3 to come), Addition
                                                (present), Ordering (present), Multiplication
Aim/NumberSystems/NaturalNumbers/Satisfies/     step 2: the contract satisfies the algebra and the order
                                                (AddCancelCommMonoid and TotalOrder present)
Aim/NumberSystems/NaturalNumbers/Constructions/LeanNat/
                                                the default model: its operations, the computable
                                                iteration, and step 1 under Satisfies/ (present in part)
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
