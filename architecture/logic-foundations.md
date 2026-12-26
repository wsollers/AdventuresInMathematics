# Logic Foundations: One Sentential Core, Extended

This is the design for backlog item LOGIC-001. It describes one logic that
starts as propositional (sentential) logic and grows, by named extensions, into
first-order logic, first-order logic with equality, second-order logic with
full and with Henkin semantics, and modal logic. Model theory and proof theory
are consumers of the same definitions. It does not authorize implementation.

The definitions under [Core definitions](#core-definitions) were typechecked
against `Aim.Set` in a scratch file on 29 November 2026, together
with the language of arithmetic, the sentence `∀ x, ¬ (S x = 0)`, and a proof
that the host `Nat` structure satisfies it. No Lean file was added to the
project. On 30 November 2026 the definitions were rewritten with the
metalanguage names `MetaSet` and `MetaTuple`, and the first-order part was
typechecked again in that form. `Semantics.Equivalent` was added the same day
and typechecked with the interface theorems listed for it under
[Proof obligations](#proof-obligations).

## Requirements

1. Distinct objects for the things the textbooks distinguish: a **language**
   `L`, the **terms** and **formulas** of `L`, an **`L`-structure**, a
   **theory** (a set of sentences of `L`), and a **model** of a theory.
2. One sentential core. The connectives, their truth conditions, and the
   propositional proof rules are stated once and inherited by every later
   logic.
3. Every extension is named and comes with the theorem that makes it an
   extension. Nothing is "the same idea again in a new file".
4. Consequence, validity, soundness and completeness are defined once, for
   every logic.
5. Model theory and proof theory import the logic layer's syntax and
   semantics. They do not redefine them.
6. The logic layer sits beneath the mathematics it will later describe. It
   depends only on the metalanguage
   (`Aim/MetaLanguage/MetaLanguageAggregator.lean`), which supplies its sets,
   tuples, lists, multisets and trees; see
   [What logic may import](#what-logic-may-import). It imports nothing from
   `Algebra`, `NumberSystems`, `Topology` or `Analysis`.
7. Real theories can be written down. Peano arithmetic, ZFC and NBG are the
   acceptance tests; see [Test theories](#test-theories).

## The constraint that shapes the design

A Lean inductive type is closed. A quantifier constructor cannot be added to
a propositional formula type later, so "extending a logic" cannot mean adding
constructors. Each extension is one of three things:

- **Instantiation.** A parameter is filled in (the atoms, the language).
- **Translation.** A map between two formula types, with a theorem that it
  preserves satisfaction or derivability.
- **Restriction.** The same syntax, read in a smaller class of models.

## The design on one page

Sharing happens at three levels.

| Level | What it is | Stated |
| --- | --- | --- |
| 1. Interface | `Semantics`, `Calculus`, consequence, `Sound`, `Complete` | once, for any formula type |
| 2. Sentential core | `⊥` and `→`, their truth conditions, the propositional calculus and its derived rules | once, for any formula type that has them |
| 3. Each logic | only what is new: quantifier rules, equality axioms, relation variables, boxes | once per logic |

The extensions, and what kind each one is:

| Extension | Kind | The theorem that makes it an extension |
| --- | --- | --- |
| Propositional → first-order | new formula type on the same core; translation back | Every first-order formula is a propositional formula over its **prime formulas** (atomic formulas and `∀`-formulas). A tautology of the skeleton is valid, and derivable. Enderton §2.4. |
| First-order → with equality | restriction: one binary symbol, models restricted to **normal** ones | Consequence in normal models equals consequence from the equality axioms (by the quotient structure). Completeness with equality is then a corollary. |
| First-order → second-order | new formula type with relation variables; `Term` is reused unchanged; translation in | The embedding of first-order formulas preserves satisfaction. |
| Second-order full → Henkin | restriction, run backwards: one syntax, one satisfaction definition, a structure names its **admissible** relations | Full semantics is the case "every relation is admissible", so a Henkin-valid sentence is valid in full semantics. |
| Propositional → modal | new formula type on the same core, with a family of boxes | The standard translation into first-order logic preserves truth at a world. Validity on a frame is a second-order statement. |

Linear temporal logic needs a binary `until`. It is its own formula type on the
same core and is not part of this item.

## Vocabulary

| Word | Meaning | Lean |
| --- | --- | --- |
| Language | function and relation symbols, each with an arity | `Language` |
| Term, formula | the syntax of `L` | `Term L`, `Formula L` |
| Sentence | a formula with no free variable | a predicate on `Formula L` |
| `L`-structure | a carrier `M` with an interpretation of every symbol | `Structure L M` |
| Theory | a set of sentences of `L` | `MetaSet (Formula L)` |
| Model of `T` | an `L`-structure in which every sentence of `T` is true | `S ⊨ T` |
| Consequence | true in every model of `T` in the class `K` | `Semantics.Consequence` |
| Derivation | a finite proof object in one calculus | a `Type`; derivability is `Nonempty` of it |

Three questions stay separate everywhere: is `φ` **true in this structure**,
is it a **consequence of this theory**, and is it **valid** (true in every
structure of the language).

## Core definitions

```lean
/-! Level 1: what every logic shares -/

structure Semantics (F : Type u) (M : Type v) where
  sat : M → F → Prop

def Semantics.Consequence {F : Type u} {M : Type v} (S : Semantics F M)
    (K : MetaSet M) (T : MetaSet F) (φ : F) : Prop :=
  ∀ m, m ∈ K → (∀ ψ, ψ ∈ T → S.sat m ψ) → S.sat m φ

/-- Equality of value: the same truth value in every model in `K`. -/
def Semantics.Equivalent {F : Type u} {M : Type v} (S : Semantics F M)
    (K : MetaSet M) (φ ψ : F) : Prop :=
  ∀ m, m ∈ K → (S.sat m φ ↔ S.sat m ψ)

structure Calculus (F : Type u) where
  Derives : MetaSet F → F → Prop

def Sound {F : Type u} {M : Type v} (C : Calculus F) (S : Semantics F M)
    (K : MetaSet M) : Prop :=
  ∀ T φ, C.Derives T φ → S.Consequence K T φ

def Complete {F : Type u} {M : Type v} (C : Calculus F) (S : Semantics F M)
    (K : MetaSet M) : Prop :=
  ∀ T φ, S.Consequence K T φ → C.Derives T φ

/-! Level 2: the sentential core -/

class Sentential (F : Type u) where
  falsum : F
  imp : F → F → F

inductive SententialFormula (A : Type u) : Type u where
  | atom : A → SententialFormula A
  | falsum : SententialFormula A
  | imp : SententialFormula A → SententialFormula A → SententialFormula A

/-! Level 3: first-order -/

structure Language where
  Func : Nat → Type u
  Rel : Nat → Type u

inductive Term (L : Language.{u}) : Type u where
  | var : Nat → Term L
  | app {k : Nat} : L.Func k → MetaTuple (Term L) k → Term L

inductive Formula (L : Language.{u}) : Type u where
  | rel {k : Nat} : L.Rel k → MetaTuple (Term L) k → Formula L
  | falsum : Formula L
  | imp : Formula L → Formula L → Formula L
  | all : Formula L → Formula L

structure Structure (L : Language.{u}) (M : Type v) where
  func {k : Nat} : L.Func k → MetaTuple M k → M
  rel {k : Nat} : L.Rel k → MetaTuple M k → Prop

def Formula.Sat {L : Language.{u}} {M : Type v} (S : Structure L M) :
    (Nat → M) → Formula L → Prop
  | a, .rel r ts => S.rel r fun i => (ts i).eval S a
  | _, .falsum => False
  | a, .imp φ ψ => Formula.Sat S a φ → Formula.Sat S a ψ
  | a, .all φ => ∀ x : M, Formula.Sat S (push x a) φ

/-- The propositional skeleton: prime formulas become atoms. -/
def Formula.skeleton {L : Language.{u}} : Formula L → SententialFormula (Formula L)
  | .falsum => .falsum
  | .imp φ ψ => .imp φ.skeleton ψ.skeleton
  | φ => .atom φ

/-- Equality is a symbol read as identity. -/
def Structure.Normal {L : Language.{u}} {M : Type v} (S : Structure L M)
    (e : L.Rel 2) : Prop :=
  ∀ a b : M, S.rel e (pair a b) ↔ a = b

/-- Second order: a Henkin structure names the relations quantifiers range over. -/
structure HenkinStructure (L : Language.{u}) (M : Type v) extends Structure L M where
  admissible : (k : Nat) → MetaSet (MetaTuple M k → Prop)
```

`SecondOrderFormula L` adds two constructors to the first-order shape: a relation
variable applied to terms, and `all₂ k` binding a relation variable of arity
`k`. Its satisfaction clause for `all₂ k` ranges over `S.admissible k`.
`ModalFormula A B` is the core plus `box : B → …`, read in a Kripke model with
one accessibility relation per `b : B`.

### Decisions built into these definitions

- **`Semantics` and `Calculus` are structures, not instance-resolved classes.**
  One formula type carries several semantics (full and Henkin, arbitrary and
  normal) and several calculi (Hilbert, natural deduction, sequent). They are
  named values, chosen explicitly.
- **Truth is `Prop`-valued in every logic.** A `Bool` evaluator exists only
  for decidable fragments, with a theorem that it reflects `Sat`. The
  `TruthValue` and `Arity` types in `Aim/Logic/Syntax.lean` are not needed.
- **Variables are de Bruijn indices in `Nat`, and an assignment is
  `Nat → M`.** `∀` pushes a value onto the assignment. Capture is impossible
  by construction. The cost is that Enderton's "`t` is substitutable for `x`
  in `φ`" has no direct counterpart; that notion is studied on paper.
- **Arguments are `MetaTuple (Term L) k`, which is `Fin k → Term L`, not a
  list.** `Term` is then an ordinary inductive type and structural recursion
  works without extra machinery.
- **Second-order logic has relation variables only.** Function variables are
  replaced by their graphs. This is what lets `Term` be shared unchanged.
- **Domains are nonempty** because an assignment exists.

## Identity of syntax and equality of value

Two formulas can be the same in three ways. The three are different
relations and never share a symbol. Recorded with the user on 30 November
2026.

| Relation | Between | Meaning | Lean |
| --- | --- | --- | --- |
| Syntactic identity | two formulas | they are the same formula | `φ = ψ` on the formula type |
| Same value in a model | two formulas and a model `m` | both true in `m` or both false in `m` | `S.sat m φ ↔ S.sat m ψ` |
| Logical equivalence | two formulas and a class of models `K` | the same value in every model in `K` | `S.Equivalent K φ ψ` |

**Syntactic identity** is Lean's `=` on the formula type. It is not a new
relation. A formula is a tree, and two trees are equal exactly when they were
built the same way. It is decidable when the symbols have decidable equality.
Two settled decisions make it coarser than Enderton's identity of strings:

- With de Bruijn indices, `∀x P(x)` and `∀y P(y)` are the same tree. Identity
  of trees is identity up to renaming of bound variables.
- With defined connectives (decision 1), `¬φ` and `φ → ⊥` are the same tree.

Identity of strings is `=` on `MetaList` of symbols. Unique readability
(proof obligation 3) connects the two levels for propositional logic.

**Equality of value** has two strengths. In one model it is the `↔` in the
table and has no name. Over a class of models it is `Semantics.Equivalent`,
defined once for every logic. It is never written with `=`: `p → p` and
`q → q` are equivalent and are not the same formula.

**How they differ** is Leibniz's law. Syntactic identity respects every
property of formulas, including length. Equivalence respects only the
properties the semantics can see: it is a congruence, not an identity. The
replacement theorem says so for `→`.

Three neighbouring notions are also separate:

- **Provable equivalence**, `⊢ φ ↔ ψ` in a calculus. Soundness and
  completeness say it agrees with logical equivalence.
- **The object-language `=`**, a relation symbol between terms (decision 3).
- **Two terms with the same value**: `t₁.eval S a = t₂.eval S a`. This is
  what the symbol `=` means in a normal structure.

`Aim/IdentityAndEquality` is the mathematics-facing development of identity,
and later of equivalence and congruence. The logic layer does not import it:
the identity of the metalanguage is Lean's `=`.

## Who owns what

| Folder | Owns |
| --- | --- |
| `Aim/Logic` | the interface, the sentential core, and for each logic its language, syntax, structures, satisfaction, and one calculus with soundness and completeness |
| `Aim/ModelTheory` | homomorphisms, embeddings, substructures, elementary equivalence, compactness and its uses, categoricity |
| `Aim/ProofTheory` | natural deduction and sequent calculus, their equivalence with the Hilbert calculus, normalization, cut elimination |

The stubs `ModelTheory/Language.lean`, `ModelTheory/Structure.lean`,
`ModelTheory/Satisfaction.lean` and `ModelTheory/Completeness.lean` were
removed on 20 December 2026 at the user's request, and
`ModelTheory/LanguageStructure.lean` was added with `Language` and
`Language.Structure` after Marker's *Model Theory*, Definitions 1.1.1 and
1.1.2. The table above gives languages and structures to `Aim/Logic`.
The user, 20 December 2026: "There will be similar structures in logic for
prop, fol, sol, as well as in proof theory. once they are all defined we
will do some rework. but right now everything is independent." So each
subject defines its own for now, and the table is revisited in that rework.
A further stub,
`ProofTheory/Syntax.lean`, was removed on 20 December 2026, when the
`Aim/ProofTheory` stubs were replaced by placeholders for the systems HK, LK,
LK* and LJ of Ono's *Proof Theory and Algebra in Logic*. Files are created only when they have a first definition, and
declarations go directly in `namespace Aim`.

Completeness is proved for one calculus and transferred to the others through
the equivalence theorems in `Aim/ProofTheory`.

## What logic may import

The worry is circularity: logic is used to describe sets and numbers, so it
must not be built from them. Lean rejects an import cycle outright, so a
circle cannot form unnoticed. The risk that remains is drift, where a set file
later comes to depend on the project's numbers and logic inherits that
dependency. The rule below prevents it.

- **The metalanguage.** Logic takes its data structures from
  `Aim/MetaLanguage`: `MetaSet`, `MetaTuple`, `MetaList`, `MetaMultiset` and
  `MetaTree`. Logic statements use these names. Identity is Lean's `=`; see
  [Identity of syntax and equality of value](#identity-of-syntax-and-equality-of-value).
- **Sets.** `MetaSet X` is today the typed set `Aim.Set X` under a second
  name, defined in `Aim/MetaLanguage/Set.lean`. Through it logic may use the
  files now under `Aim/SetTheory` (the contract, the typed construction, the
  interface, and the membership, subset, algebra, complement, difference,
  indexed and set-predicate theorems).
  On 29 November 2026 that folder imported only itself. `Aim.Set` is a
  predicate on Lean's kernel and needs no other mathematics. If a set file
  that logic uses comes to need anything on the "not allowed" list,
  `MetaSet` becomes a predicate type of the metalanguage's own and logic
  stops importing `Aim/SetTheory`.
- **Not allowed.** General relations and functions (`Aim/Relations`,
  `Aim/Relations/Functions`, SET-001), cardinality, ordinals, and every number system.
  Stage 6 adds the relations interface to the list when it starts, for
  accessibility relations.
- **Natural numbers.** Arities, variable indices and lengths are the host
  `Nat`. This is the one place the metalanguage must supply something that
  the project also constructs: Lean's `Nat` plays the part of Enderton's
  Chapter 0. The project's natural numbers meet it only in a bridge, the
  Peano test.
- **Finite.** A finite set of formulas is the set of members of a host
  `List`. It is never defined through the project's natural numbers.
- **Enforcement.** `scripts/check_conventions.py` checks the logic layer's
  imports against this list when the first logic file is added.

## Proof obligations

1. **Interface.** Consequence is monotone in the theory and antitone in the
   class of models. Soundness plus completeness plus finiteness of derivations
   gives compactness, stated once. Equivalence is reflexive, symmetric and
   transitive; the same formula is equivalent to itself; and two formulas are
   equivalent exactly when each is a consequence of the other.
2. **Sentential core.** Replacement: for a semantics that gives `→` its
   truth condition, equivalence is a congruence for `→`. For any calculus
   containing the propositional axioms
   and modus ponens: the deduction theorem and the derived rules. Soundness
   and completeness for `SententialFormula`. A decision procedure for tautologies
   that returns a proof or a countervaluation.
3. **Strings.** Expressions as finite sequences of symbols, well-formed
   formulas as the least closed set, and unique readability: the well-formed
   strings correspond one-to-one with `SententialFormula`. The strings are over the
   primitive symbols (`⊥`, `→`, parentheses, sentence symbols), not Enderton's
   five connectives, because the correspondence is one-to-one only then. This
   is the only place unique readability is a theorem; for an inductive type it
   is constructor injectivity. Shape-level facts about Enderton's own syntax
   (his §1.1 exercises on length and connective counts) stay on paper unless
   the deferred connective-set parameter is taken up.
4. **First-order.** Free variables, sentences, substitution, and the
   substitution lemma. Satisfaction depends only on the free variables. The
   skeleton theorem. Soundness and completeness.
5. **Equality.** The equality axioms hold in normal structures. The quotient
   of a structure by its interpretation of `=` is normal and satisfies the
   same sentences.
6. **Second-order.** The first-order embedding preserves satisfaction.
   Henkin-valid implies valid in full semantics. Completeness for Henkin
   semantics with comprehension. No completeness claim for full semantics.
7. **Bridges, outside the logic layer.** An arithmetic sentence is true in the
   project's natural-number construction exactly when the corresponding
   project theorem holds.

## Test theories

A theory test passes when the language is declared, every axiom is a formula
proved to be a sentence, every axiom schema is a function from formulas to
sentences, and the listed structure facts are proved. Tests live under
`tests/` until a consumer needs the theory in the library.

| Theory | Language | What it exercises |
| --- | --- | --- |
| Peano, first-order | `0`, `S`, `+`, `·`, `=` | Function symbols and nested terms. Induction as a schema, which needs substitution and universal closure. A model on hand: the host `Nat` now, the project's natural numbers through a bridge later. A one-element structure as a non-model, refuting "`0` is not a successor". |
| Peano, second-order | the same | Induction as one sentence with a relation variable. Each first-order induction instance follows from it in a Henkin structure with comprehension. Categoricity in full semantics is stated here. |
| ZFC | `∈`, `=` | A language with no function symbols. Defined notions (`⊆`, `∅`, pairs) as formula abbreviations, not symbols. Separation and replacement as schemas with parameters. `∃!` built from equality. Syntax only: no model is exhibited. |
| NBG | `∈`, `=` | A finite list of axioms where ZFC has schemas. Sets among classes, by the relativization `Set(x) := ∃ Y, x ∈ Y`. |

Peano is the required test: it is the smallest, it has a structure to check
against, and it reaches both first and second order. ZFC is second. NBG comes
after relativization exists (stage 5) and is not required.

## Queries and what can be promised

A query is a `Decidable` instance or a search procedure over these
definitions. It is not a separate string language. Formula notation uses
Lean's `syntax` and macros, as the set-builder notation does.

| Setting | Guarantee |
| --- | --- |
| Classical propositional logic | a terminating decision: a checked proof or a countervaluation |
| First-order truth in an explicitly finite structure | terminating evaluation |
| First-order validity | proof search finds a proof of a valid sentence; no terminating decision |
| Second-order, full semantics | sound methods only; no complete calculus exists |
| Second-order, Henkin semantics | completeness for the matched calculus; no decision procedure |

A general query answers **proved** (with a certificate and its assumptions),
**refuted** (with a checked structure or valuation), or **unknown**.

## Stages

Each stage proves what it states before the next stage is scaffolded.

0. **Interface.** `Semantics`, `Calculus`, consequence, equivalence, `Sound`,
   `Complete`, `Sentential`.
1. **Propositional.** Syntax, strings and unique readability, valuations,
   the defined connectives with their truth conditions and rules, the Hilbert
   calculus over the sentential core, soundness, completeness, the decision
   procedure. Reading Units A–C.
2. **First-order.** Language, terms, formulas, substitution, structures,
   satisfaction, the skeleton theorem, the calculus, soundness. Test:
   first-order Peano. Reading Units D–E.
3. **Equality.** Normal structures, equality axioms, the quotient theorem.
   Test: ZFC.
4. **Completeness and compactness** for first-order logic.
5. **Second-order.** `SecondOrderFormula`, Henkin and full semantics, the
   embedding, relativization, completeness for Henkin semantics. Test:
   second-order Peano.
6. **Modal.** Formulas, Kripke semantics, K and its extensions, the standard
   translation. Needs the relations interface (SET-001).

Stages 0 and 1 depend only on the metalanguage and the allowed set files.
Model theory and proof theory start after stage 4.

## Dependencies not yet in the repository

- **Lindenbaum's lemma** (stage 4, and strong completeness in stage 1) is
  proved by enumeration (decision 5). The enumeration of formulas is a
  hypothesis until it is derived from an enumeration of the symbols, which
  needs a pairing function on the host `Nat`. Zorn's lemma is not needed
  before model theory; it sits behind the deferred order-theory work.
- **Completeness for Henkin semantics** is obtained by translating into
  single-sorted first-order logic with a predicate for each kind of object
  (decision 4; Enderton §§4.3–4.4). Relativization has to be defined and
  proved first.
- **Validity in full second-order semantics** depends on the universe level
  of the carrier, so its statement carries one. First-order validity does
  not, by the downward Löwenheim–Skolem theorem.

## Decisions

All seven were settled with the user on 29 November 2026. Each records what
was chosen and, where something was put off, the trigger for revisiting it.

1. **Primitive connectives.** *Settled 29 November 2026.* The formula trees
   have `⊥` and `→` only. `¬`, `∧`, `∨`, `↔`, `∃` and `◇` are definitions;
   each gets its truth condition, its introduction and elimination rules, and
   notation that displays it as written. Building these up is part of the
   propositional stage. This is a choice about the tree, one layer below the
   layer where a language is declared and sentences are written; at that layer
   every connective is available.
   Deferred: a propositional formula type that takes its set of connectives as
   a parameter, so that Enderton's five-connective language is an instance and
   the reduction to `⊥`, `→` is a theorem. Revisit when functional
   completeness (Enderton §1.5) is formalized. Revisit the primitives
   themselves if intuitionistic logic is added, which needs `∧`, `∨` and `∃`
   primitive.
2. **Sets of formulas.** *Settled 29 November 2026; revised 30 November
   2026.* Theories and sets of formulas are `MetaSet`, the metalanguage's
   set. `MetaSet X` is today an abbreviation for the typed set `Aim.Set X`,
   under the import rule in
   [What logic may import](#what-logic-may-import). The typed set is safe to
   borrow because it is a predicate and its folder imports nothing else.
   The first version of this decision had logic write `Aim.Set` directly and
   left `MetaSet` without a consumer. The revision keeps the name, so that
   the day borrowing becomes circular only `Aim/MetaLanguage/Set.lean`
   changes. The earlier `MetaSet`, a separate structure with its own
   certificate, is removed.
   Deferred: `MetaSet` as its own predicate type. Revisit when a set file
   that logic uses needs the logic layers, a number system, relations,
   functions, cardinality or ordinals.
3. **Equality.** *Settled 29 November 2026.* Equality is a binary relation
   symbol of the language, read in normal structures. First-order logic
   without equality is the same formula type in a language without the
   symbol. The quotient theorem carries completeness across. `Formula` has no
   `equal` constructor.
4. **Sorts.** *Settled 29 November 2026.* First-order logic is single-sorted.
   Several kinds of object are handled by relativization: a predicate for
   each kind and quantifiers of the form `∀ x, N(x) → …`. NBG and Henkin
   completeness both use it (Enderton §4.3). A many-sorted formula type is not
   planned.
5. **Lindenbaum's lemma.** *Settled 29 November 2026.* Proved by enumeration.
   Completeness is stated for a language that comes with an enumeration of its
   formulas; that a language with enumerable symbols has enumerable formulas
   is a separate theorem. Stages 1–5 and the test theories need nothing more.
   Deferred: the proof by Zorn's lemma, for languages of any size. Revisit at
   the first model-theory result that needs an uncountable language, such as
   the upward Löwenheim–Skolem theorem.
6. **Names.** *Settled 29 November 2026.* `Language`; `SententialFormula A`,
   `Formula L` (first-order), `SecondOrderFormula L`, `ModalFormula A B`;
   `Term L`; `Structure L M` and `HenkinStructure L M`; `Semantics`,
   `Calculus`, `Sentential`. All are declared directly in `Aim`. A file that
   opens the `Lean` namespace writes `Aim.Term` in full.
7. **First calculus.** *Settled 29 November 2026.* A Hilbert calculus. It is
   the calculus soundness and completeness are proved for; natural deduction
   and sequent calculus follow in `Aim/ProofTheory` with equivalence theorems.
   - The sentential core has three axioms and modus ponens:
     `φ → (ψ → φ)`, `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`, and
     `((φ → ⊥) → ⊥) → φ`. Enderton's chapter 1 has no calculus, so these do
     not come from him.
   - First-order logic adds Enderton's quantifier axioms (§2.4, groups 2–4),
     restated for de Bruijn indices, with generalizations of axioms as axioms
     and modus ponens as the only rule.
   - Enderton's group 1, "every tautology is an axiom", is a theorem here: a
     formula whose sentential skeleton is a tautology is derivable. A
     derivation therefore does not match one in the book line for line.
   - Enderton's equality axioms (groups 5–6) are the equality theory of
     decision 3.

## Superseded

LOGIC-001 was previously a small interface for the logical laws used by
mathematics, with Lean's `Prop` as its construction and certificate. That
scope is withdrawn. Under this design `Prop`, with `False` and `→`, is one
more formula type with the sentential core, read in the one-point semantics.
Stating that is not a commitment of this item.
