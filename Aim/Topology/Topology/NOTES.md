# Topology: working notes

Notes taken while working through
[Topology.lean](Topology.lean) one item at a time. Started on
7 December 2026. William writes the Lean; these notes record what each item
says in the book, how it is written in Lean, what was chosen, and where it
stands.

Sources: Munkres, *Topology*, §12, pp. 76–77 (read for these notes);
Sutherland, *Introduction to Metric and Topological Spaces*, Definition 7.1,
p. 77. The design is in
[spaces-and-euclidean-notes.md](../../../architecture/spaces-and-euclidean-notes.md),
section "Decisions of 7 December 2026".

## Where each item stands

| # | Item | Munkres | Lean name in the file | Status |
| --- | --- | --- | --- | --- |
| 1 | A topology on a set | p. 76, Definition | `IsTopology` (was `Topology` until 7 December 2026) | definition compiles |
| 2 | Indiscrete (trivial) topology | p. 77, Example 2 | `IndiscreteTopology`, `TrivialTopology` | collection defined; "it is a topology" not yet stated |
| 3 | Open set | p. 76 | `IsOpen` | definition compiles; whether to keep it is open |
| 4 | Discrete topology | p. 77, Example 2 | | not written |
| 5 | Finite complement topology | p. 77, Example 3 | | not written; needs "finite" |
| 6 | Finer, coarser, strictly finer, strictly coarser | p. 77, Definition | | not written |
| 7 | Comparable | p. 77, Definition | | not written |
| 8 | Larger, smaller | p. 77, remark after the definition | | not written |

`Topology.lean` compiles (7 December 2026, after the unfinished `example`
was removed). Worked examples go in [Examples.lean](Examples.lean), which
imports `Topology.lean` and is listed in the folder's aggregator. It has no
examples yet.

## 1. A topology on a set

**In the book.** A topology on a set `X` is a collection `T` of subsets of
`X` such that:

1. `∅` and `X` are in `T`;
2. the union of the sets of any subcollection of `T` is in `T`;
3. the intersection of the sets of any finite subcollection of `T` is in `T`.

**In Lean.**

```lean
structure Topology {X : Type u} (T : Collection X) : Prop where
  empty_mem : ∅ ∈ T
  univ_mem : Set.univ ∈ T
  sUnion_mem : ∀ C : Collection X, C ⊆ T → ⋃₀ C ∈ T
  inter_mem : ∀ U V : Set X, U ∈ T → V ∈ T → U ∩ V ∈ T
```

**How to read it.**

| Lean | Meaning |
| --- | --- |
| `X : Type u` | the set `X` |
| `T : Collection X` | a collection of subsets of `X` |
| `: Prop` | the whole structure is a statement about `T`: "`T` is a topology on `X`" |
| `empty_mem`, `univ_mem` | axiom 1, as two fields; `Set.univ` is all of `X` |
| `sUnion_mem` | axiom 2; `C ⊆ T` says `C` is a subcollection, `⋃₀ C` is the union of its sets |
| `inter_mem` | axiom 3, for two sets |

**Choices made.**

- The intersection axiom is for two sets, which is Sutherland's (T2).
  Munkres says "any finite subcollection". The finite case follows from the
  two-set case by induction, and stating it needs a notion of "finitely
  many", which the project does not have yet.
- `X` is not required to be non-empty. Sutherland requires it; Munkres does
  not.

**Open.** The name. The file has `Topology`; the design and the file's own
header say `IsTopology`. `IsTopology T` reads "`T` is a topology" and
follows `IsUpperBound` in the naming conventions.

**Lean learned here.**

- `structure … : Prop where` gives several conditions one name. Each line
  after `where` is a field: a name, a colon, a statement.
- From `h : Topology T`, each axiom is available by name: `h.empty_mem`,
  `h.inter_mem U V hU hV`.
- To prove `Topology T`, supply all four fields.

## 2. Indiscrete (trivial) topology

**In the book.** The collection consisting of `X` and `∅` only is a topology
on `X`. Munkres gives it two names, the indiscrete topology and the trivial
topology.

**In Lean.**

```lean
def IndiscreteTopology {X : Type u} : Collection X :=
  { U : Set X | U = ∅ ∨ U = Set.univ }

abbrev TrivialTopology {X : Type u} : Collection X :=
  IndiscreteTopology
```

**What this is and is not.** The definition is the collection. That it is a
topology is a separate claim, with four parts to prove. The unfinished
`example` on line 37 is where that claim goes.

**Open.**

- The statement and proof that the collection is a topology.
- Capitalisation. By the naming conventions, a definition that returns a
  set starts lowercase: `indiscreteTopology`, `trivialTopology`.

**Lean learned here.**

- An `example` needs a colon and a statement after its arguments, then
  `:= by` and a proof, or `where` and the fields. The error
  `unexpected token 'end'; expected ':=', 'where' or '|'` means the
  statement is missing.
- `IndiscreteTopology` alone does not say which `X` it is about. Giving its
  type settles it: `(IndiscreteTopology : Collection X)`.

## 3. Open set

**In the book.** With a topology `T` on `X` given, a subset `U` of `X` is an
open set of `X` if it belongs to `T`.

**In Lean.**

```lean
def IsOpen {X : Type u} (T : Collection X) (S : Set X) : Prop :=
  S ∈ T
```

**Open.** Whether to keep this form. The design has two definitions of
"open": `TopologicalSpace.IsOpen` (membership in the topology of the space)
and `MetricSpace.IsOpen` (by balls). This one is a third, stated for a bare
collection, and it does not ask that `T` be a topology.

## Questions and troubles

Every question William asks and every error he meets while working on this
folder is recorded here, in the order it came up, with his own words where
there were any. The entry says what the trouble was, the short answer, and
whether it is settled. This log is the main purpose of the notes.

### Q1. The syntax of a definition (7 December 2026)

**Asked:** "Give me the lean syntax of a definition".

**Answer.** There are three forms.

- `def Name {X : Type u} [LE X] (S : Set X) (x : X) : Prop := body`. Curly
  braces are arguments Lean works out, square brackets are structures Lean
  finds, round brackets are arguments you write. After the last colon is the
  type of the result; `Prop` makes it a statement, `Set X` makes it a set.
- `structure Name … : Prop where`, then one field per line (`name :
  statement`), for a definition that is a list of axioms.
- `class Name (X : Type u) where`, written like a structure, used in square
  brackets so that Lean supplies it.

**Status:** settled. Used for `Topology`, `IndiscreteTopology` and `IsOpen`.

### Q2. How to write an example (7 December 2026)

**Asked:** "How do I do an example".

**Answer.** An `example` is a theorem with no name: arguments, a colon, the
statement, then `:= by` and a proof. To show that something satisfies a
structure, write `where` after the statement and give each field as
`fieldName := proof`. Use `example` for a worked case or a test, `theorem`
for anything cited later, `instance` to give a class to a particular set for
good.

**Status:** settled as syntax. No example in this folder compiles yet.

### Q3. Error: the example with no statement (7 December 2026)

**The trouble.** In `Topology.lean`:

```lean
example {X : Type u}(T : Collection X)(S : Set X)

  { U : Set X}
```

**Message:** `unexpected token 'end'; expected ':=', 'where' or '|'`.

**Cause.** The example had arguments and no statement. Lean skipped the
comments below it, reached `end Aim`, and reported that it was still waiting
for the colon and the statement. Because this is a parse error, nothing
after it in the file was checked.

**Status:** the example was removed from `Topology.lean`. The claim it was
for, "the indiscrete collection is a topology", is not yet stated.

### Q4. Saying "the real numbers" (7 December 2026)

**Asked:** "I want to Make a Topology CompleteOrderedField R. Do i have to
Say RealNumbers. And then teest some sets are open. Do we need to declare a
section and declare a variable or what?"

**Answer.**

- No type called `RealNumbers` is needed. The hypothesis is written in the
  arguments: `{R : Type u} [CompleteOrderedField R]`. It reads "let `R` be a
  complete ordered field", and every construction of the real numbers will
  satisfy it.
- No `section` and no `variable` line. By the project's convention each
  definition, theorem and example states its own type arguments, first.
- Ask for the weakest structure that the statement uses. Open intervals and
  "there are `a < x < b`" use only the order, so `[OrderedField R]` is
  enough for the standard topology and for testing that an interval is open.
  `[CompleteOrderedField R]` is needed only when a proof uses a supremum.
- A definition that does not mention `R` in its arguments needs its type
  written where it is used: `(standardTopology : Collection R)`.
- A test that a set is open has the shape
  `example {R : Type u} [OrderedField R] : IsOpen (T : Collection R) (Set.Ioo 0 1) := by …`.

**Where the standard topology is in the book.** Munkres defines it in §13,
p. 81, as the topology generated by the open intervals `(a, b)`. That is
after §12, where the list in `Topology.lean` is. Written out with no mention
of a basis: a set `U` belongs to it when every `x` in `U` has an open
interval around it that lies inside `U`.

**Status:** the setup is settled and was checked in a scratch file. The
standard topology is not written.

### Q5. The power set of `R` (7 December 2026)

**Asked:** "How do I say the Powerset of R?"

**Answer.** `R` is a type, and a power set is taken of a set. Take it of all
of `R`: `𝒫 (Set.univ : Set R)`. The result is a `Collection R`. The symbol
comes from `Aim/SetTheory/Powerset.lean`. The membership lemma is
`mem_powerset_iff : S ∈ 𝒫 T ↔ S ⊆ T`, in
`Aim/SetTheory/Theorems/Powerset.lean`. The same collection is
`(Set.univ : Collection R)`; the theorem `powerset_univ` says the two are
equal.

**Status:** settled.

### Q6. Errors: `𝒫` unknown, then a collection where a statement belongs (7 December 2026)

**The trouble.**

```lean
def standardTopology {R : Type u} [OrderedField R] : Collection R :=
  { U : Set R | 𝒫 (Set.univ : Set R) }
```

**First message:** `Unknown identifier 𝒫`. Cause: the file did not import
`Aim.SetTheory.Powerset`. Fixed by the import.

**Second message:**

```
Type mismatch
  𝒫 Set.univ
has type
  Collection R
but is expected to have type
  Prop
```

**Cause.** After the bar in `{ U : Set R | … }` Lean expects a statement
about `U`. `𝒫 (Set.univ : Set R)` is a collection, not a statement. The
power set is the result wanted, not the condition.

**Also.** The name said "standard" but the intent was all subsets of `R`,
which is the discrete topology. In the standard topology `[0, 1]` is not
open.

**Status:** settled later the same day. William rewrote it in
`Examples.lean` as `def SampleTopology … : Collection R := 𝒫 (Set.univ : Set R)`,
with no set-builder, and it compiles.

### Q7. Set-builder notation, and whether all subsets of `R` is too big (7 December 2026)

**Asked:** "How do I use the Lean set Builder Notation. I am trying to Build
a topology of R. based on all the powersets of R. 1 I am not sure I can do
that because that is a big set."

**Answer, the notation.** `{ x : X | statement about x }` is the set of all
`x` in `X` for which the statement holds.

- After the bar goes a statement, true or false for each `x`.
- The type before the bar decides the type of the set: `{ x : R | … }` is a
  `Set R`; `{ U : Set R | … }` is a `Collection R`.
- If the set already has a name, no builder is needed.
- In a proof, `Set.mem_setOf_iff` turns `a ∈ { x | P x }` into `P a`.

**Answer, the collection wanted.** There is one power set of `R`: the
collection of all its subsets. Three ways to write it, all the same
collection:

```lean
𝒫 (Set.univ : Set R)
(Set.univ : Collection R)
{ U : Set R | U ⊆ Set.univ }
```

**Answer, the size.** It is not too big. In mathematics the power set of any
set is a set; it is larger than `R` by Cantor's theorem, and that is no
obstacle. In Lean a set is given by its membership condition, so nothing is
listed or stored.

**Status:** answered. Not yet used in the file (see Q6).

### Q8. The intersection axiom for finitely many sets (7 December 2026)

**William's comment in `Topology.lean`, line 26:** "This needs to be set to
the finite intersection".

**Answer.** Stating it for finitely many sets needs a definition of
"finite", which the project does not have yet; it is designed under CARD-001
(`architecture/cardinality.md`). The two-set form in the file is
Sutherland's (T2) and gives the finite case by induction, so it is not a
weaker axiom.

**Status:** open, William's to decide. Nothing blocks on it.

### Q9. Proving that an interval is open in the collection of all subsets (7 December 2026)

**Asked:** "I need help on how to do this in lean", with this in
`Examples.lean`:

```lean
example {R : Type u} [OrderedField R] :
    IsOpen (SampleTopology : Collection R) (Set.Ioo 0 1) := by
  unfold IsOpen
  unfold SampleTopology
  have hIntervalInTopologey := (Set.Ioo (0 : R) 1) ∈ SampleTopology
  sorry
```

**What is right.** The statement is right and the file compiles, with one
`sorry`. The two `unfold` steps are right: they turn the goal into
`Set.Ioo 0 1 ∈ 𝒫 Set.univ`.

**The trouble: the `have` line.** There is no error message, which is why
it is hard to see. `have name := expression` gives `name` whatever the
expression is. Here the expression is a statement, so the InfoView shows
`hIntervalInTopologey : Prop`. It is the statement itself with a name, not a
proof of it, and it cannot be used to close anything.

- To claim a fact and prove it: `have name : statement := proof`, or
  `have name : statement := by` and tactics. The statement goes after a
  colon, the proof after `:=`.
- `have name := proof` (no colon) is for when a proof is already in hand
  and Lean can read off what it proves.

**The second trouble: the fact claimed is the goal.** The statement in the
`have` is exactly what remains to be proved after the two `unfold` steps.
A `have` is for a stepping stone; when the fact is the goal, work on the
goal.

**Hints for the rest.**

1. The goal says a set belongs to a power set. Q5 names the lemma that says
   what that means. An `↔` lemma is applied to the goal with `rw [lemma]`.
   It is in `Aim/SetTheory/Theorems/Powerset.lean`, which the file does not
   import yet, and its full name starts with `Set.`.
2. What is left is "a set is a subset of all of `R`". That is a lemma too,
   also named in Q5's neighbourhood: every set is a subset of the universal
   set. A goal that a lemma states outright is closed with `exact`.

Claude checked in a scratch file that this path closes the goal in two
steps after the `unfold`s.

**Status:** settled the same day; see Q15 for the finished proof.

### Q10. The power set theorems do not resolve (7 December 2026)

**Asked:** "I cant get PowerSet theorem imports to resolve".

**Message:** `Unknown constant Aim.Set.mem_powerset_iff`.

**Cause.** There are two files called `Powerset.lean`:

| File | Import line | Holds |
| --- | --- | --- |
| `Aim/SetTheory/Powerset.lean` | `import Aim.SetTheory.Powerset` | the definition `Set.powerset` and the symbol `𝒫` |
| `Aim/SetTheory/Theorems/Powerset.lean` | `import Aim.SetTheory.Theorems.Powerset` | the theorems: `mem_powerset_iff`, `powerset_univ` and the rest |

`Examples.lean` imported the first only. The theorems need the second. The
second imports the first, so one line is enough. The same split holds for
the other set files: the definition is directly under `Aim/SetTheory/`, its
theorems under `Aim/SetTheory/Theorems/`. `subset_univ` is in
`Theorems/Subset.lean`, which the power set theorems already bring in.

**Two more troubles in the same attempt.**

```lean
have hMem : Set.mem_powerset_iff (Set.Ioo 0 1) SampleTopology
have hMem : S ∈ SampleTopology := Set.mem_powerset_iff (Set.Ioo 0 1) SampleTopology
```

- First line: a lemma name is in the place of the statement. A lemma is a
  proof, so it goes after `:=`, never after the colon. The line also has no
  `:=`, which gives `unexpected token 'have'; expected ':=' or '|'`.
- Second line: the lemma is an `↔`, `S ∈ 𝒫 T ↔ S ⊆ T`. It is not by itself
  a proof of `S ∈ 𝒫 T`. And its `S` and `T` are in curly braces, so they are
  not written as arguments; Lean reads them off.

**Using an `↔` lemma.** Three ways, shown on a different statement
(`Nat.lt_succ_iff : a < b + 1 ↔ a ≤ b`):

```lean
example (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  rw [Nat.lt_succ_iff]            -- rewrite the goal: it becomes a ≤ b
  exact h

example (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  exact Nat.lt_succ_iff.mpr h     -- right to left: from a ≤ b get a < b + 1

example (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  have hlt : a < b + 1 := Nat.lt_succ_iff.mpr h
  exact hlt
```

`.mp` goes left to right, `.mpr` right to left. `rw` replaces the left side
by the right side in the goal.

**Status:** settled. The import was added and the lemma resolves; see Q15.

### Q11. "Function expected" at `Set.mem_univ` (7 December 2026)

**Asked:** "What's wrong at line 34", with

```lean
rw [Set.mem_powerset_iff]
have hMemUniv := Set.mem_univ (Set.Ioo (0 : R) 1)
exact Set.mem_univ (Set.Ioo (0 : R) 1)
```

**What is right.** The import now resolves, and `rw [Set.mem_powerset_iff]`
works. After it the goal is `Set.Ioo 0 1 ⊆ Set.univ`.

**Message at line 34:**

```
Function expected at
  Set.mem_univ
but this term has type
  ?m.19 ∈ Set.univ
```

**Cause, the message.** `Set.mem_univ` states `x ∈ Set.univ` with `x` in
curly braces: `theorem mem_univ {X : Type u} {x : X} : x ∈ univ`. A
curly-brace argument is not written; Lean works it out. So `Set.mem_univ`
is already a finished proof, and giving it an argument is "applying" a
proof as if it were a function. That is what "Function expected" means.

- Round brackets in a lemma, `(S : Set X)`: you write the argument.
- Curly braces, `{x : X}`: you do not. To give it anyway, name it:
  `Set.mem_univ (x := a)`.

**Cause, the mathematics.** It is also the wrong lemma for this goal.
`mem_univ` is about an element belonging to `univ` (`∈`). The goal is about
a set being a subset of `univ` (`⊆`). Had the argument been accepted, the
line would say "the interval is an element of the set of all sets", which
is true but is not the goal.

**Hint.** Read the goal's symbol and look for the lemma whose statement has
the same shape. The goal is `… ⊆ Set.univ`. The lemma about `⊆` and `univ`
takes the set in round brackets.

**How to see a lemma's statement.** Put `#check Set.mem_univ` on its own
line, or hover the name in VS Code. The brackets in the output say which
arguments are written.

**Status:** settled. William used `Set.subset_univ`; see Q15.

### Q12. Is the universe a collection of sets or the real numbers? (7 December 2026)

**Asked:** "Topology is a collection of sets. PowerSet is a collection of
sets. Universe. Is it a collection of sets or the real numbers in this
case."

**Answer.** In this proof it is the real numbers. `Set.univ` means
"everything of the type it is given", so its type decides:

| Written | Type | What it is |
| --- | --- | --- |
| `(Set.univ : Set R)` | `Set R` | all of `R`: the real numbers, as a set of elements |
| `(Set.univ : Collection R)` | `Set (Set R)` | all subsets of `R`: a collection of sets |

In `𝒫 (Set.univ : Set R)` and in the goal `Set.Ioo 0 1 ⊆ Set.univ`, it is
the first: the set `R` itself.

**The three levels.** Everything in this file is on one of three levels,
and the type says which.

| Level | Type | Examples |
| --- | --- | --- |
| element | `R` | `0`, `1`, `x` |
| set of elements | `Set R` | `Set.Ioo 0 1`, `Set.univ`, `∅` |
| collection of sets | `Collection R`, which is `Set (Set R)` | a topology, `𝒫 Set.univ`, `SampleTopology` |

`∈` goes up one level. `⊆` stays on one level.

| Statement | Levels | Reads |
| --- | --- | --- |
| `x ∈ Set.Ioo 0 1` | element `∈` set | `x` is in the interval |
| `Set.Ioo 0 1 ⊆ Set.univ` | set `⊆` set | the interval is inside `R` |
| `Set.Ioo 0 1 ∈ 𝒫 Set.univ` | set `∈` collection | the interval is one of the subsets of `R` |
| `Set.Ioo 0 1 ∈ SampleTopology` | set `∈` collection | the interval is open |

`mem_powerset_iff` is the bridge between the third row and the second: a
set is a member of the power set of `T` exactly when it is a subset of `T`.
That is why the `rw` turned an `∈` goal into a `⊆` goal, and why the lemma
needed afterwards is about `⊆`, not `∈`.

**Status:** answered.

### Q13. "Then my def of IsOpen is bad" (7 December 2026)

**Said:** after Q12, "Then my def of IsOpen is bad."

**Answer.** It is not. The definition is

```lean
def IsOpen {X : Type u} (T : Collection X) (S : Set X) : Prop :=
  S ∈ T
```

and `S ∈ T` is set `∈` collection, one level up, which is the right pair of
levels. It is Munkres's sentence (p. 76): a subset of `X` is open when it
belongs to the collection `T`.

**Where the worry came from.** The proof ended at a `⊆` statement, which
looks unrelated to "open". The `⊆` did not come from `IsOpen`. It came from
the particular collection: a power set is defined by `⊆`. `IsOpen` only says
"is a member of `T`"; what membership then means depends on `T`.

| `T` | `IsOpen T S` unfolds to | then, by the definition of `T` |
| --- | --- | --- |
| `𝒫 (Set.univ : Set R)` | `S ∈ 𝒫 Set.univ` | `S ⊆ Set.univ` |
| `IndiscreteTopology` | `S ∈ { U \| U = ∅ ∨ U = Set.univ }` | `S = ∅ ∨ S = Set.univ` |
| the standard topology | `S ∈ { U \| … }` | every `x` in `S` has an open interval around it inside `S` |

**What happened in the file.** `rw [Set.mem_powerset_iff]` was commented
out along with the two `mem_univ` lines. The `rw` line was correct and
should come back. Only the `mem_univ` lines were wrong.

**Still true from item 3.** `IsOpen` does not ask that `T` be a topology,
and it is a third `IsOpen` beside the two in the design. Those are design
choices, not errors.

**Status:** answered. The definition stands.

### Q14. Unfolding `Set.univ` (7 December 2026)

**Shown:** the proof with a third unfold,

```lean
unfold IsOpen
unfold SampleTopology
unfold Set.univ
```

and the goal `Set.Ioo 0 1 ∈ 𝒫 {_x | True}`.

**What happened.** `unfold Set.univ` replaced `Set.univ` by its definition,
`{_x | True}`: the set of all `x` for which `True` holds, which is every
`x`. The goal is still correct, and it is now harder: no lemma is stated
about `{_x | True}`. The lemmas are stated about `Set.univ`.

**The rule.** Unfold your own definitions (`IsOpen`, `SampleTopology`) to
see what they say. Do not unfold the set operations (`univ`, `∅`, `∪`, `∩`,
`𝒫`). Each has a membership lemma that says what it means, and the project
rule is that proofs cite those lemmas. For `𝒫` it is
`Set.mem_powerset_iff`; for `⊆ univ` it is `Set.subset_univ`.

**The second block in the InfoView.** `⊢ {X : Type ?u.15} → Set X` is not a
second goal. The InfoView says "1 goal". It is the type of the name under
the cursor (`Set.univ`), shown in the "expected type" part of the panel.

**The path.** Delete `unfold Set.univ`. After the two unfolds:

1. `rw [Set.mem_powerset_iff]` turns the goal into `Set.Ioo 0 1 ⊆ Set.univ`.
2. `Set.subset_univ` states exactly that for any set. Its set is in round
   brackets, so the interval is written as its argument.

**Status:** settled; see Q15.

### Q15. The first finished proof, and the union of two intervals (7 December 2026)

**William's proof.**

```lean
example {R : Type u} [OrderedField R] :
    IsOpen (SampleTopology : Collection R) (Set.Ioo (0 : R) 1) := by
  unfold IsOpen
  unfold SampleTopology
  rw [Set.mem_powerset_iff]
  exact Set.subset_univ (Set.Ioo (0 : R) 1)
```

It is complete. Reading it: say what "open" means, say what the collection
is, turn "member of the power set" into "subset", and cite "every set is a
subset of the whole set".

**One error left in the file.** A `sorry` was still on line 33, below the
finished proof. Message: `No goals to be solved`. Cause: the proof was
already closed by `exact`, so the next tactic had nothing to work on. Delete
the `sorry`.

**Asked:** "now how do i send in (0,1) U (2,3)".

**Answer.** The union of two sets is written with `∪` (typed `\cup` or
`\un`):

```lean
Set.Ioo (0 : R) 1 ∪ Set.Ioo 2 3
```

- The first `(0 : R)` tells Lean the type; the other three numbers follow
  from it.
- `2` and `3` need one more import, `Aim.Algebra.Numerals`. Without it the
  message is `failed to synthesize OfNat R 2`. Lean itself gives a meaning
  to `0` and `1` in a field; the project's `Numerals.lean` gives a meaning
  to every numeral from `2` up, as that many ones added together.
- In the statement, the union is in round brackets as the second argument
  of `IsOpen`.

**What to notice.** In this topology the proof does not change at all,
because every set is a subset of `R`. That is what "discrete" means: every
set is open. The union will be worth more as an example in a topology where
openness has to be earned.

**Status:** the single-interval example is done. The union is William's to
write.

### Q16. `failed to synthesize OfNat R 2`: is `(2 : R)` needed? (7 December 2026)

**Asked:** "Do I have to R : more numerals", with the message
`failed to synthesize instance of type class OfNat R 3` (and the same for
`2`), several times over.

**Answer.** No. Writing `(2 : R)` would not help, and it is not needed.

**How to read the message.** `OfNat R 3` is Lean's name for "a meaning for
the numeral `3` in the type `R`". The message says Lean already knows `3`
should be an element of `R` ("the expected type is `R`"). What it cannot
find is what `3` *is* in `R`. So the type is not the problem; the missing
meaning is.

**Cause.** The file does not import `Aim.Algebra.Numerals`. A field gives a
meaning to `0` and `1`. The meaning of `2`, `3` and every larger numeral
(that many ones added together) is supplied by that file.

**Fix.** One import line: `import Aim.Algebra.Numerals`.

**Why the message appears so many times.** `2` and `3` are each written
twice, in the statement and again in the last line of the proof, and each
use is reported.

**What is right.** The statement and the proof of the union example are
correct as written. With the import the file compiles.

**Status:** open until the import is added.

### Rename (7 December 2026)

At William's request Claude renamed `SampleTopology` to `SampleTopology_01`
in `Examples.lean` (five places). Earlier entries in this log keep the old
name, as it was when they were written.

### Q17. How what is written compares with the design (7 December 2026)

**Asked:** "I think Topology works decently. Please compare it to what we
came up with and identify the gaps, not theorems or defs to be added, but
the nature of Topology itself and all the syntactic sugar it needs".

The design is "Decisions of 7 December 2026" in
`architecture/spaces-and-euclidean-notes.md`. Each claim marked "tested"
was compiled in a scratch file against `Topology.lean` as it stands.

**What matches the design.**

- The four axioms, the two-set intersection, and no requirement that `X` be
  non-empty.
- The topology is a collection, `T : Collection X`, and "open" is
  membership, `S ∈ T`.
- Two topologies on one set are two collections with no second type, so
  they can be compared by `⊆` (tested). This is the layer Munkres §12 lives
  on, and the list in the file (finer, coarser, comparable) needs nothing
  more.

**Gaps in the nature of the thing.**

1. *There is the statement "`T` is a topology" and no object that is a
   topology.* `Topology T` is a `Prop`. Nothing holds a collection together
   with the proof that it is a topology. The design's answer is the class
   `TopologicalSpace X` (the collection `opens` and the proof
   `isTopology`). That file is empty.
2. *"Let `X` be a topological space" cannot be said.* Every statement has
   to carry `(T : Collection X) (h : Topology T)` by hand.
3. *`IsOpen` does not know about topologies.* It takes any collection.
   The two finished examples prove `IsOpen` and never use the structure
   `Topology`; nothing in the folder uses it yet.
4. *The named collections are called topologies and are not shown to be.*
   `IndiscreteTopology` and `SampleTopology_01` are collections. The name
   promises more than the definition gives until the claim is proved.
5. *One type, one space.* When the class exists, a type gets one topology
   as its instance. The examples file puts several topologies on `R`. On
   the collection layer that is free. On the class layer each needs a local
   instance (tested: `letI : TopologicalSpace R := ⟨T, h⟩`) or its own name
   for the set of points, as with the tuples.
6. *The set as a space.* The coercion that lets a subset be a set of points
   is not written, so an interval cannot yet carry a topology of its own.
7. *The name `Topology` is taken by the statement.* The design calls the
   statement `IsTopology`. If an object "a topology on `X`" is ever wanted,
   `Topology` is the natural name for it and is not free.
8. *`[OrderedField R]` on `SampleTopology_01` is not used.* The collection
   of all subsets exists on every set. The order is needed only by the
   intervals in the examples.

**Gaps in the sugar.**

1. *The type ascription is not needed.* `IsOpen SampleTopology_01
   (Set.Ioo (0 : R) 1)` compiles (tested): the set tells Lean which `R`.
   It is needed only when nothing else in the statement mentions `R`.
2. *A carrier in round brackets reads better.* `def discreteTopology
   (X : Type u) : Collection X` is used as `discreteTopology R` (tested).
3. *Dot notation.* If `IsOpen` is declared as `Collection.IsOpen`, then
   `T.IsOpen U` works (tested).
4. *`IsOpen T S` is a second spelling of `S ∈ T`.* The book writes
   `U ∈ T`, and the collection layer already has that notation.
5. *The root name `IsOpen` shadows the others.* With `open
   TopologicalSpace`, `IsOpen U` still means the collection one and fails
   (tested; the message is `Application type mismatch … expected
   Collection ?m`). Inside `namespace TopologicalSpace` it resolves
   correctly (tested), and so does the full name. The same will hold for
   `MetricSpace.IsOpen`.
6. *`unfold` in place of membership lemmas.* The examples unfold `IsOpen`
   and the collection. The project's habit is one membership lemma per
   definition, cited with `rw`.
7. *Capitalisation and the file header.* A definition that returns a
   collection starts lowercase; the header says `IsTopology` and the
   structure is `Topology`.

**Status:** answered. Which gaps to close, and in what order, is William's
decision.

### Import for the topological space file (7 December 2026)

At William's request Claude added `import Aim.Topology.Topology.Topology`
to `Aim/Topology/TopologicalSpaces/TopologicalSpace.lean`. That file can now
use `Topology`, `IsOpen` and `Collection`. It still has no declarations and
no `universe u` line.

### Rename: `Topology` to `IsTopology` (7 December 2026)

At William's request Claude renamed the structure `Topology` to
`IsTopology`, in `Topology.lean` (the structure) and in
`TopologicalSpace.lean` (the type of the class field). `Topology.lean` and
`Examples.lean` compile. This settles the open name in item 1 and gap 7 of
Q17. Earlier entries keep the old name, as it was when they were written.

### Q18. Errors in the first version of `TopologicalSpace.lean` (7 December 2026)

William wrote the class, `TopologicalSpace.IsOpen` and a first space,
`TopologicalSpaces.RealLine`. After the rename the file reports three
errors and a warning. None comes from the rename.

**1. `31:84: Unknown identifier b`.**

```lean
def TopologicalSpace.IsOpen {X : Type u} [TopologicalSpace X] (U : Set X) : Prop := b
  U ∈ opens
```

A stray `b` after `:=`. Lean reads `b U ∈ opens`, with `b` as a function.

**2. `37:2: isTopology is not a field of structure TopologicalSpace`, and
`34:82: Fields missing: IsTopology`.** One cause, two messages. The class
declares the field with a capital, `IsTopology : IsTopology opens`, and
`RealLine` fills in `isTopology`, lowercase. Lean is case-sensitive, so it
sees an unknown field and a missing one. By the naming conventions a field
that is a proof is written lowercase: `isTopology`. The capitalised word is
the name of the statement; the lowercase word is the name of the proof of
it.

**3. Warning: `Definition Aim.TopologicalSpaces.RealLine of class type must
be marked with @[reducible] or @[implicit_reducible]`.** `RealLine` is a
`def` whose value is a `TopologicalSpace R`, a class. Lean warns because a
plain `def` of a class is neither found automatically nor unfolded when two
spaces are compared. The choice to make is what `RealLine` is for:

- `instance`, if `R` should always carry this topology. Then
  `[TopologicalSpace R]` is found automatically, and `R` cannot be given
  another topology as an instance.
- `@[reducible] def`, if it is one topology among several on `R`, brought
  in by hand where it is wanted.

**What is right.** The class is the design's. The condition in `opens` is
the standard topology on the line, written without a basis: every `x` in
`U` has an open interval around it inside `U` (Q4). Leaving `isTopology` as
`sorry` at first is reasonable; its four parts are real proofs.

**Also noticed.** The namespace is `TopologicalSpaces` (plural) in
`TopologicalSpaces.RealLine` and `TopologicalSpace` in the class. They are
two different namespaces.

**Status:** open. William's to fix.

### Q19. Writing `a < x ∧ x < b` as "strictly between" (7 December 2026)

**Asked:** "How do i write this as a strictly betweens: a < x ∧ x < b".

**Answer.** The project has it: `StrictlyBetween a x b`, in
`Aim/OrderTheory/Between.lean`. The middle element is the middle argument,
so it reads left to right as `a < x < b`. It is defined as exactly
`a < x ∧ x < b`. The inclusive form is `Between a x b`, for `a ≤ x ≤ b`.

- Import: `import Aim.OrderTheory.Between`.
- To use a hypothesis `h : StrictlyBetween a x b`: `h.1` is `a < x` and
  `h.2` is `x < b` (tested). `unfold StrictlyBetween at h` shows the
  conjunction.
- To prove one from `h1 : a < x` and `h2 : x < b`: `exact ⟨h1, h2⟩`
  (tested).

**A second way to say the same thing.** `x ∈ Set.Ioo a b`: `x` belongs to
the open interval. The lemma `Set.mem_Ioo_iff` turns it into
`a < x ∧ x < b`; that lemma is still a hole (`sorry`) in
`Aim/OrderTheory/Intervals.lean`.

**Status:** answered.

### Q20. `unfold IsTopology` fails (7 December 2026)

**Shown:** the goal

```
⊢ IsTopology {U | ∀ (x : R), x ∈ U → ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U}
```

and the message `Tactic unfold failed to unfold IsTopology`.

**Cause.** `unfold` replaces a name defined with `def` by its body.
`IsTopology` is a `structure`. A structure has no body to substitute; it is
a bundle of four fields. So there is nothing to unfold.

**What to do with a goal that is a structure.** Open it into its fields.
Three ways, all tested on this goal:

```lean
isTopology := by
  constructor
  · sorry        -- empty_mem
  · sorry        -- univ_mem
  · sorry        -- sUnion_mem
  · sorry        -- inter_mem
```

```lean
isTopology := by
  constructor
  case empty_mem => sorry
  case univ_mem => sorry
  case sUnion_mem => sorry
  case inter_mem => sorry
```

```lean
isTopology := {
  empty_mem := by sorry
  univ_mem := by sorry
  sUnion_mem := by sorry
  inter_mem := by sorry }
```

`constructor` gives one goal per field, in the order of the structure, each
labelled with the field's name in the InfoView.

**The rule, with Q14.** `unfold` is for names made with `def` (`IsOpen`,
`SampleTopology_01`, `StrictlyBetween`). A `structure` is opened with
`constructor` when it is the goal, and with `h.fieldName` when it is a
hypothesis.

**First step inside each field.** Each goal is "this set belongs to
`{U | …}`". `rw [Set.mem_setOf_iff]` turns that into the condition, and
`intro x hx` then gives a point `x` of the set (tested on `empty_mem`).

**What each field will need** (Claude's reading; not proved):

| Field | Idea | Needs |
| --- | --- | --- |
| `empty_mem` | there is no `x` in `∅`, so nothing to show | the fact that nothing belongs to `∅` |
| `sUnion_mem` | `x` is in some `V` of the collection; `V` gives `a`, `b`; `Set.Ioo a b ⊆ V ⊆ ⋃₀ C` | `Set.mem_sUnion_iff`; sets and logic only |
| `univ_mem` | any interval around `x` is inside `R`, but an `a < x < b` has to be produced, for example `x - 1` and `x + 1` | order facts such as `0 < 1` and `x < x + 1` |
| `inter_mem` | take the larger of the two left ends and the smaller of the two right ends | `max`, `min` and their lemmas (step 5 of the order of work, not stated yet), and `Set.mem_inter_iff` |

So `empty_mem` and `sUnion_mem` can be done with what the project has;
`inter_mem` waits on order lemmas. Corrected in Q21: the two order lemmas
that `univ_mem` needs are already stated, as holes.

**The warning** about `@[reducible]` is the one from Q18, item 3: `RealLine`
is a `def` of a class. It is a warning, not an error.

**Status:** open. William's to continue.

### Q21. The field `univ_mem` of the line: proving a "there exist" (7 December 2026)

**Shown:** the goal

```
⊢ Set.univ ∈ {U | ∀ (x : R), x ∈ U → ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U}
```

**What it says.** All of `R` is open: every `x` has an open interval around
it that lies inside `R`. The second half is free, since everything lies
inside `R`. The work is to name two elements `a` and `b` with `a < x < b`.

**Steps.**

1. `rw [Set.mem_setOf_iff]` and `intro x hx`, as in Q20. The goal becomes
   `∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ Set.univ`.
2. Choose `a` and `b`. Lean cannot choose them. Something below `x` and
   something above it.
3. Hand them over (next paragraph). Two goals are left: `StrictlyBetween a x b`
   and `Set.Ioo a b ⊆ Set.univ`.
4. `StrictlyBetween a x b` is an "and", so `constructor` splits it into
   `a < x` and `x < b`.
5. The subset goal is the lemma from Q15.

**Lean technique: proving `∃`.** Give the witness and leave the rest as a
goal. `?_` means "a goal I will prove next". Shown on other statements:

```lean
example : ∃ n : Nat, n + 2 = 5 := by
  refine ⟨3, ?_⟩          -- the witness is 3; one goal left: 3 + 2 = 5
  rfl

example : ∃ m n : Nat, m < n ∧ n < 10 := by
  refine ⟨1, 2, ?_, ?_⟩   -- two witnesses, two goals left
  · decide
  · decide
```

The angle brackets are typed `\<` and `\>`. An `∃ a b, P ∧ Q` takes two
witnesses and then the two parts, all in one pair of brackets.

**The order lemmas.** With `x + 1` above and `x - 1` below:

| Fact | Lemma | File | Proved? |
| --- | --- | --- | --- |
| `x < x + 1` | `lt_add_one x` | `Aim/Algebra/Theorems/OrderedField/Signs.lean` | no, a hole |
| `x - 1 < x` | `sub_lt_iff_lt_add : a - c < b ↔ a < b + c` turns it into `x < x + 1` | `Aim/Algebra/Theorems/OrderedField/Subtraction.lean` | no, a hole |

Both are stated and compile, so the proof can cite them. Both are `sorry`
inside, so the field will be proved only up to those two holes.

Claude checked in a scratch file that these steps close the goal.

**Status:** open. William's to write.

### Q22. The constants `0` and `1` of a field, and the field `empty_mem` (7 December 2026)

**Asked:** "How do i get the constants 0 1 on the field?", with this in the
`empty_mem` case:

```lean
rw [Set.mem_setOf_iff]
intro x hx
refine ⟨R.Zero, R.One, ?_, ?_ ⟩
```

**Answer, the constants.** They are written `0` and `1`. Where Lean cannot
tell the type, `(0 : R)` and `(1 : R)`. Inside `refine ⟨0, 1, ?_, ?_⟩` the
goal already says the witnesses are elements of `R`, so plain `0` and `1`
work (tested).

`R.Zero` is not a name. `R` is a type, and a type has no fields to reach
with a dot. `Zero` is the name of the class that says "this type has a
`0`"; the element it supplies is written `0`.

**The trouble behind the question: this case needs no witnesses.** After
`intro x hx` the context holds `hx : x ∈ ∅`. Nothing belongs to the empty
set, so `hx` is impossible, and from an impossible hypothesis any goal
follows. Looking for `a` and `b` is the wrong road here: `0 < x < 1` could
not be proved for an arbitrary `x` anyway.

**Lean technique: a hypothesis that cannot hold.** Shown on another
statement (`Nat.not_lt_zero n : ¬ n < 0`):

```lean
example (n : Nat) (h : n < 0) : n = 42 := by
  exact absurd h (Nat.not_lt_zero n)     -- h and its negation: anything follows

example (n : Nat) (h : n < 0) : n = 42 := by
  exfalso                                 -- change the goal to False
  exact Nat.not_lt_zero n h               -- a "not" applied to the fact gives False
```

- `absurd h hn` takes a fact and its negation and proves any goal.
- `exfalso` replaces the goal by `False`. A proof of `¬ P` is a function
  from `P` to `False`, so applying it to a proof of `P` closes the goal.

**The lemma for this case.** `Set.notMem_empty : x ∉ ∅`, in
`Aim/SetTheory/Theorems/Membership.lean`. Its `x` is in curly braces, so it
is written with no argument (Q11).

**For `univ_mem`, where witnesses are needed.** `0` and `1` will not do
there either: `x` is arbitrary, and `0 < x < 1` fails for `x = 5`. The
witnesses have to be built from `x` (Q21).

Claude checked in a scratch file that both techniques close `empty_mem`.

**Status:** open. William's to write.

### Import for the order lemmas (7 December 2026)

At William's request Claude added
`import Aim.Algebra.Theorems.OrderedField.Signs` to
`TopologicalSpace.lean`. It supplies `lt_add_one` and `zero_lt_one`.
`sub_lt_iff_lt_add` is in a different file,
`Aim.Algebra.Theorems.OrderedField.Subtraction`; at William's next request
Claude added that import as well.

### Q23. Why `x < x + 1` is not closed by `trivial` (7 December 2026)

**Asked:** "Why when i get a goal to x < x + 1 isnt a trivial closure?"

**Answer.** Because it is not true by definition; it is a small theorem.

- `trivial` tries a short fixed list: the goal is `True`, the goal is
  literally one of the hypotheses, the two sides are equal by unfolding
  definitions, or a hypothesis is `False`. It does not search for lemmas
  and it knows no arithmetic.
- In an ordered field, `<`, `+` and `1` are given by axioms, not by
  computation. `x < x + 1` follows from two of them: `0 < 1`, and adding
  the same element to both sides keeps `<`. Someone has to put those two
  together. That someone is the lemma `lt_add_one`.
- Even for Lean's own natural numbers `trivial` fails on `n < n + 1`
  (tested: `Tactic assumption failed`). There a decision procedure, `omega`,
  does it. No such procedure exists for an arbitrary ordered field in this
  project, because the project owns its mathematics and takes no tactic
  that carries mathematical content.

**What closes it.** `exact lt_add_one x` (tested). For the other half,
`x - 1 < x`: `rw [sub_lt_iff_lt_add]`, then the same lemma.

**Why `trivial` did work twice in the same proof.**

| Place | What `trivial` saw | Why it worked |
| --- | --- | --- |
| `empty_mem`, with `hx : x ∈ ∅` | unfolding `∅`, `hx` is `False` | a false hypothesis closes any goal |
| the last bullet of `univ_mem`, goal `r ∈ Set.univ` after `rw [Set.univ]` | the goal is `True` | `True` is trivial |

Both are true by definition, once the set is unfolded. `x < x + 1` is not.
The test: if a statement needs an axiom of the field to be true, `trivial`
cannot do it.

**A note on style.** Those two `trivial`s work by looking inside `∅` and
`Set.univ`. The project's rule is that proofs cite the membership lemmas
(`Set.notMem_empty`, `Set.mem_univ`, `Set.subset_univ`) and do not unfold
the set operations. The proofs are correct either way.

**Where the file stands.** `TopologicalSpace.lean` compiles. `empty_mem` is
done. `univ_mem` has two `sorry`s, the two inequalities. `sUnion_mem` and
`inter_mem` are `sorry`.

**Status:** answered.

### Q24. The field `sUnion_mem` of the line: reading a long goal (7 December 2026)

**Said:** "Oh my. That is the longest one we've done", with the goal

```
C ⊆ {U | ∀ (x : R), x ∈ U → ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U} →
  ⋃₀ C ∈ {U | ∀ (x : R), x ∈ U → ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U}
```

**How to read it.** The long set-builder appears twice and is the same
both times: it is "the open sets of the line". Call it `T`. Then the goal
is short:

    C ⊆ T → ⋃₀ C ∈ T

"If every set in the collection `C` is open, then the union of `C` is
open." The length is the definition of `T` written out twice, not the
difficulty.

**The proof in words.** Take `x` in the union. Then `x` is in some set `V`
of `C`. `V` is open, so there are `a`, `b` with `a < x < b` and
`(a, b) ⊆ V`. The same `a` and `b` work for the union, because
`V ⊆ ⋃₀ C`.

**Each sentence as a Lean move.**

| Sentence | Move | Lemma or technique |
| --- | --- | --- |
| suppose every set in `C` is open | `intro C hC` (or `intro hC` if `C` is already in the context) | |
| to show the union is open, take `x` in it | `rw [Set.mem_setOf_iff]`, `intro x hx` | as in Q20 |
| `x` is in some `V` of `C` | rewrite `hx`, then take it apart | `Set.mem_sUnion_iff`, `rw … at hx`, `obtain` |
| `V` is open | apply `hC` to `V` | `Set.subset_def` turns `C ⊆ T` into "for every set, in `C` implies in `T`" |
| so there are `a`, `b` for `x` in `V` | apply that to `x`, take it apart | `Set.mem_setOf_iff … at`, `obtain` |
| use the same `a`, `b` | `refine ⟨a, b, …, ?_⟩` | Q21 |
| `(a, b) ⊆ V ⊆ ⋃₀ C` | chain two inclusions | `Set.subset_trans`, `Set.subset_sUnion` |

**Lean technique: `rw … at h`.** `rw [lemma] at h` rewrites the hypothesis
`h` instead of the goal.

**Lean technique: taking apart a "there exists" you have.** `refine ⟨…⟩`
(Q21) builds an `∃`. `obtain ⟨…⟩ := h` opens one: it gives names to the
witness and to each part of what is known about it. On another statement:

```lean
example (h : ∃ n : Nat, n + 2 = 5 ∧ n < 10) : ∃ m : Nat, m < 10 := by
  obtain ⟨n, hsum, hlt⟩ := h     -- n is the witness; hsum and hlt are the two facts
  exact ⟨n, hlt⟩
```

**Lean technique: using a "for all" you have.** A hypothesis
`h : ∀ x, P x → Q x` is a function. `h a ha` is `Q a`, given `ha : P a`.
`have hV := hC V hVC` names the result.

**Imports.** `Set.subset_sUnion` is in
`Aim/SetTheory/Theorems/Indexed.lean`; `Set.subset_trans` is in
`Aim/SetTheory/Theorems/Subset.lean`. `Set.subset_sUnion` is stated and is
still a hole.

Claude checked in a scratch file that this path closes the goal in eleven
lines.

**Where the file stands.** `empty_mem` done. `univ_mem`: the lower
inequality is done (`rw [sub_lt_iff_lt_add]`, `exact lt_add_one x`); the
upper one, `x < x + 1`, is still `sorry`.

**Status:** open. William's to write.

### Q25. Stuck in the middle of `sUnion_mem` (7 December 2026)

**Asked:** "neeed hint", with

```lean
case sUnion_mem =>
  intro c lhs
  rw [Set.mem_setOf_iff]
  intro x hx
  rw [Set.sUnion] at hx
  obtain ⟨co, hco⟩ := hx
  rw [Set.subset_def] at lhs
  have qq := lhs co hco.1
  sorry
```

**What is right.** Every line. The context at the `sorry` (reproduced in a
scratch file) is:

```
hco : co ∈ c ∧ x ∈ co
qq  : co ∈ {U | ∀ (x : R), x ∈ U → ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U}
⊢ ∃ a b, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ ⋃₀ c
```

In words: `x` is in the set `co`, `co` is one of the sets of `c`, and `qq`
says `co` is open.

**The trouble.** `qq` holds the needed fact in folded form, "`co` belongs
to the open sets", and it is not clear how to get at what is inside.

**Hints, in order.**

1. `qq` has the same shape the goal had at the start: membership in
   `{U | …}`. The same lemma opens it, pointed at the hypothesis:
   `rw [… ] at qq`. Afterwards `qq` reads "for every `x` in `co` there are
   `a`, `b` …".
2. That is a "for all". Feed it the `x` of the context and the proof that
   `x` is in `co`. That proof is the second half of `hco`.
3. The result is a "there exist". Open it with `obtain`, with four names:
   the two witnesses, the between fact, the inclusion in `co`.
4. The goal is a "there exist" with the same `a`, `b`. Three of its four
   parts are now in hand; the fourth is `Set.Ioo a b ⊆ ⋃₀ c`, from
   `Set.Ioo a b ⊆ co` and `co ⊆ ⋃₀ c`.

**Small things.**

- `rw [Set.sUnion] at hx` unfolds the definition of the union. It works.
  The membership lemma `Set.mem_sUnion_iff` gives the same result without
  unfolding (Q14).
- `hco.1` and `hco.2` are the two halves of an "and". `obtain ⟨co, hcoC, hxco⟩ := hx`
  would name them separately in one step.
- The collection is named `c`. The project's convention is an uppercase
  letter for a set and for a collection.

**Status:** open. William's to finish.

### Q26. Is `RealLine` sufficient to be the topology of the real line? (7 December 2026)

**Asked:** "is my topological spaces RealLine sufficent ot be the topology
of the real line", before moving on to metric spaces.

**Where the proof stands.** `empty_mem`, `univ_mem` and `sUnion_mem` are
finished. William closed `sUnion_mem` without the hole `Set.subset_sUnion`,
by proving the inclusion directly with `Set.mem_sUnion_iff.mpr` (Q24, Q25
settled). `inter_mem` is `sorry`. The file compiles with one `sorry` and
the `@[reducible]` warning.

**Answer: the collection is the right one.** "Every `x` in `U` has an open
interval around it inside `U`" is the standard topology on the line:

- it is the topology generated by the open intervals (Munkres §13, p. 81),
  written without the word "basis";
- it is the same as the topology of the distance `|x - y|`, because the
  ball of radius `ε` around `x` is the interval `(x - ε, x + ε)`.

**What it is not yet.**

1. *Not yet proved to be a topology.* `inter_mem` is open. It is the
   two-set intersection, so it does not wait for "finite". It waits for
   `max` and `min` with their lemmas (take the larger left end and the
   smaller right end), step 5 of the order of work. Two cited lemmas,
   `lt_add_one` and `sub_lt_iff_lt_add`, are holes.
2. *Not yet attached to `R`.* It is a `def`, so Lean does not find it.
   `TopologicalSpace.IsOpen (Set.Ioo (0 : R) 1)` fails with
   `failed to synthesize TopologicalSpace R` (tested). It can be used by
   naming it: `@TopologicalSpace.IsOpen R TopologicalSpaces.RealLine U`, or
   `letI : TopologicalSpace R := TopologicalSpaces.RealLine` inside a proof
   (both tested).
3. *Not yet tested.* No set has been shown open or not open in it. `(0, 1)`
   is open; `[0, 1]` is not.

**What it does not need.** Completeness. `[OrderedField R]` is the right
hypothesis: the definition and the proof that it is a topology use only the
order. The same definition gives the usual topology on the rationals.
Completeness enters later, in theorems (connectedness, compactness of
closed bounded intervals).

**The decision that touches metric spaces.** In the design a metric space
carries its topology, and the line's metric is `|x - y|`. If `RealLine`
becomes an `instance` and the metric instance on `R` also supplies a
topology, `R` has two. They are equal as collections, but the proof that
they are equal is a theorem, not a definition. Three ways out:

| Choice | Effect |
| --- | --- |
| `RealLine` stays a named definition; the line gets its topology from the metric | no proof owed up front; "the metric topology of the line is `RealLine`" is a stated theorem |
| the metric instance on `R` is given `RealLine` as its topology | one topology on `R`, the interval one; the instance owes the proof that interval-open and ball-open agree |
| `RealLine` is the instance and there is no metric instance on `R` | not compatible with step 33 |

This is William's to decide, at step 33 at the latest. Until then
`RealLine` should not be made an `instance`.

**Status:** answered. The decision is open.

### Q27. Giving the line's metric space the topology `RealLine` (7 December 2026)

**Said:** "I was going to give the topology to the metric space when we
make it. Like MetricSpaces.RealLine and it's topology would be
TopologicalSpaces.RealLine. we would have to prove everything. But that's
what i was thinking. Opinions?"

**Claude's opinion: it is sound, and it is what the stored topology in the
design is for.** Compiled in a scratch file on top of
`TopologicalSpace.lean` as it stands, with the design's `MetricSpace`
class and the line's instance written as

```lean
instance MetricSpaces.RealLine {R : Type u} [OrderedField R] : MetricSpace R R where
  dist x y := abs (x - y)
  …
  toTopologicalSpace := TopologicalSpaces.RealLine
  isOpen_iff_ballOpen := sorry
```

What was checked (all three compile):

- `[TopologicalSpace R]` is found through the metric, with no instance
  declared for `RealLine` itself.
- The topology found is the named one: `(inferInstance : TopologicalSpace R)
  = TopologicalSpaces.RealLine` by `rfl`.
- `TopologicalSpace.IsOpen U` on the line is the interval condition by
  definition (`Iff.rfl`), and the statement "open by intervals iff open by
  balls" comes out of the stored field `isOpen_iff_ballOpen`.

**What "prove everything" comes to.**

| Owed | Where | Stands |
| --- | --- | --- |
| the four axioms for the interval collection | `TopologicalSpaces.RealLine` | three done; `inter_mem` needs `max` and `min` |
| the five axioms for `abs (x - y)` | the metric instance | the five holes now in `absolute_value_metric` |
| interval-open iff ball-open | the field `isOpen_iff_ballOpen` | not started; needs `abs (y - x) < ε ↔ x - ε < y ∧ y < x + ε` (step 27) and `min` (step 5) |

The third row is the price of this choice. With the default (topology
taken from the distance) it would be free and the first row would not be
needed for the line at all; the general theorem "the ball-open sets of any
metric space form a topology" would cover it. So this route proves the
line's topology twice over. That is duplication of the kind William wants,
and the third row is a theorem the books state anyway.

**Things to settle when it is written.**

- `TopologicalSpaces.RealLine` stays a `def` and is not made an `instance`:
  the metric supplies it. Marking it `@[reducible]` where it is defined
  removes the warning.
- The metric space is an `instance`, so that "let `R` be the line" needs no
  naming by hand.
- The names. `TopologicalSpaces` and `MetricSpaces` (plural) are namespaces
  that are not the name of a type, which the project's namespace rule does
  not provide for; and a value that is not a type or a statement starts
  lowercase by the naming rule (`realLine`). Also, with `[OrderedField R]`
  the same definition is the usual topology on the rationals, so "real" in
  the name says more than the hypothesis.

**Status:** William's thinking, with Claude's opinion. Not recorded as a
decision anywhere else.


### Rename: the folder `TopologicalSpace/` to `TopologicalSpaces/` (7 December 2026)

**Asked.** "We have a naming issue. We have TopologicalSpace/ and
MetricSpaces. we should probably pluralize the Topologies. Please do that"

**Done.** `Aim/Topology/TopologicalSpace/` is now
`Aim/Topology/TopologicalSpaces/`, and its aggregator is
`TopologicalSpacesAggregator.lean`, as the aggregator rule requires. The
file `TopologicalSpace.lean` kept its name, because it defines the class
`TopologicalSpace`. The module is now
`Aim.Topology.TopologicalSpaces.TopologicalSpace`. The imports in
`Compactness.lean`, `Connectedness.lean`, `Continuity.lean` and the two
aggregators were changed, and the links in `README.md`, `TODO.md` and the
design notes.

**Not done.** The folder `Aim/Topology/Topology/` was left as it is.
"Pluralize the Topologies" could also mean `Topologies/`. Asked whether to
rename it too, William said: "We will rename Topology later add it to the
todo". It is in the backlog as TOPO-001, deferred, in
[TODO.md](../../../TODO.md); the new name is not settled.

**Status:** done; the topology modules build.

### Q28. The metric space class and the line (7 December 2026)

**Asked.** "Wire in the MetricSpaces.lean file I made and get the definition
of metric spaces including the MetricSpaces.RealLine defined. Define the Abs
(or what its name is metric for R)"

**What was written, by Claude at William's request.**
[MetricSpaces.lean](../../MetricSpaces/Spaces/MetricSpaces.lean) was empty.
It now holds four declarations, in the form of the design of 7 December:

| Name | What it is | Proof owed |
| --- | --- | --- |
| `TopologicalSpace.BallOpen d U` | `U` is open by balls for the distance function `d` | none; a definition |
| `TopologicalSpace.ofDist d` | the topology whose open sets are the sets open by balls | `isTopology`: these sets form a topology |
| `MetricSpace X R` | the class: `dist`, the five axioms, the stored topology, `isOpen_iff_ballOpen` | none; a definition |
| `MetricSpaces.RealLine` | the instance on an ordered field `R` | `isOpen_iff_ballOpen` |

**The metric for `R`.** It already existed: `absolute_value_metric` in
[Metric.lean](../../MetricSpaces/Metric/Metric.lean), with
`absolute_distance x y = abs (x - y)`. `MetricSpaces.RealLine` takes its
distance and its five axioms from it, field by field:

```lean
instance MetricSpaces.RealLine {R : Type u} [OrderedField R] : MetricSpace R R where
  dist := absolute_value_metric.dist
  dist_self := absolute_value_metric.dist_self
  ...
  toTopologicalSpace := TopologicalSpaces.RealLine
  isOpen_iff_ballOpen := by
    sorry
```

So the five holes of `absolute_value_metric` are the only place the five
axioms are owed. Nothing was added to `Metric.lean` but a correction to its
header, which said that nothing in `Aim/MetricSpaces` depends on
`Aim/Topology`. `Spaces/` now does.

**Wiring.** `Spaces/SpacesAggregator.lean` is new and
`MetricSpacesAggregator.lean` imports it.

**How to use it.**

- "Let `(X, d)` be a metric space" is `{X : Type u} {R : Type v}
  [OrderedField R] [MetricSpace X R]`. The distance is `dist x y`.
- The axioms are `MetricSpace.dist_self`, `MetricSpace.dist_nonneg`,
  `MetricSpace.eq_of_dist_eq_zero`, `MetricSpace.dist_triangle`,
  `MetricSpace.dist_comm`. `rw [MetricSpace.dist_self]` turns `dist x x`
  into `0`.
- A metric space is a topological space without anything being said: Lean
  finds the stored topology.

**Checked on the line (scratch file, not in `Aim/`).**

- `dist x y = abs (x - y)` holds by `rfl`.
- The topology Lean finds on `R` is `TopologicalSpaces.RealLine`, by `rfl`.
- `TopologicalSpace.IsOpen U` is the interval condition, by `Iff.rfl`.

This is William's plan of Q27, now in the file.

**What is owed, and what each needs.**

- `ofDist`, field `isTopology`: four axioms for the sets open by balls. The
  intersection axiom needs the smaller of two radii (`min`, step 5 of the
  order of work).
- `RealLine`, field `isOpen_iff_ballOpen`: an interval about `x` inside `U`
  gives a ball about `x` inside `U`, and back. It needs
  `abs (x - y) < r ↔ x - r < y ∧ y < x + r` (step 27) and `min`.
- `TopologicalSpaces.RealLine`, field `inter_mem`: still open (Q26).

**Left for William.** `MetricSpace.ball`, `MetricSpace.IsOpen` and the
theorem joining it to `TopologicalSpace.IsOpen` are in the design and were
not written; they were not asked for.

**Also noticed.**

- `TopologicalSpaces.RealLine` still draws the warning that a definition of
  class type must be marked `@[reducible]`. The line's metric space works
  without it. Putting `@[reducible]` before its `def` removes the warning.
- The file is `MetricSpaces.lean` (plural) and holds the class
  `MetricSpace`; the topology file is `TopologicalSpace.lean` (singular) in
  `TopologicalSpaces/`.

**Status:** written; `lake build Aim.MetricSpaces.MetricSpacesAggregator`
succeeds with two new `sorry`s; `python scripts/check_conventions.py`
passes.

### Q29. The radius in `isOpen_iff_ballOpen` for the line (7 December 2026)

**Asked.** "MetricSpaces.lean Line 136. Need Help calculating r"

**Where he was.** In
[MetricSpaces.lean](../../MetricSpaces/Spaces/MetricSpaces.lean), field
`isOpen_iff_ballOpen` of `MetricSpaces.RealLine`, first direction: `U` is
open in the interval sense, show it is open by balls. He had

```lean
x : R
hxInU : x ∈ U
a b : R
ha : a < x ∧ x < b
hb : Set.Ioo a b ⊆ U        -- he had rewritten it with Set.subset_def
⊢ ∃ r, 0 < r ∧ {y | absolute_value_metric.dist x y < r} ⊆ U
```

and line 136 was `have hr : abs (a + b / 2)`.

**Trouble 1: which radius.** He reached for the midpoint. The ball has to
be centred at `x`, and `x` is anywhere between `a` and `b`, not in the
middle. The ball of radius `r` about `x` is the interval from `x - r` to
`x + r`. It fits inside the interval from `a` to `b` when

- `x - r ≥ a`, which is `r ≤ x - a`, the distance from `x` down to `a`, and
- `x + r ≤ b`, which is `r ≤ b - x`, the distance from `x` up to `b`.

So `r` is the smaller of the two distances:

    r = min (x - a) (b - x)

Example: `a = 0`, `b = 10`, `x = 2`. Then `r = min 2 8 = 2` and the ball is
the interval from `0` to `4`. The midpoint `5` has nothing to do with it.

**Trouble 2: the Lean at line 136.** Three things.

- After the colon of a `have` comes a statement, something that is true or
  false. `abs (a + b / 2)` is an element of `R`. This is the trouble of Q9
  again from the other side.
- `a + b / 2` is `a + (b / 2)`. The midpoint is `(a + b) / 2`.
- No `have` is needed to name `r`. The goal is a "there exists", so the
  radius is handed over with `refine`, as in Q21:
  `refine ⟨the radius, ?_, ?_⟩`. That leaves two goals: the radius is
  positive, and the ball is inside `U`.

The technique on a different statement:

```lean
example {R : Type u} [OrderedField R] (c : R) (hc : 0 < c) :
    ∃ r : R, 0 < r ∧ r ≤ c := by
  refine ⟨c, ?_, ?_⟩
  . exact hc
  . exact le_refl c
```

**Also noticed.** Lines 133 to 135 produce `h1 : x ∈ U`, which is
`hxInU` again; they can go. And `hb` is easier to use un-rewritten: with
`hb : Set.Ioo a b ⊆ U`, the tactic `apply hb` turns a goal `y ∈ U` into
`y ∈ Set.Ioo a b`.

**Hints for the two goals (not the proofs).**

- `0 < min (x - a) (b - x)`: `lt_min` needs `0 < x - a` and `0 < b - x`;
  `sub_pos` turns each into a half of `ha`.
- The ball is inside `U`: `intro y hy`, then `apply hb`. The hypothesis
  `hy` says `abs (x - y) < min (x - a) (b - x)`; `lt_min_iff` splits it
  into `abs (x - y) < x - a` and `abs (x - y) < b - x`.

All four lemmas are stated, as holes. `sub_pos` and `abs_sub_lt_iff` are
already reachable from `MetricSpaces.lean`. `lt_min` and `lt_min_iff` are
not: they need

```lean
import Aim.OrderTheory.MinMaxComparisons
```

Without it the error is `Unknown identifier lt_min`.

**Addition to Q28.** It said the two owed fields need `min` (step 5). The
`min` lemmas are stated already, in
`Aim/OrderTheory/MinMaxComparisons.lean`; what is owed there is their
proofs.

**Status:** the radius is settled; the two goals are William's to write.

### Q30. Can the theorems on `R` now be proved as the books are read? (8 December 2026)

**Asked.** "So with the real line topology and metric I should be able to
prove the thms on R as I go through the books correct ? I mean it cant now
but as I prove i can?"

**Answer.** Yes. The line is now a metric space and a topological space in
Lean, so two kinds of theorem reach it:

- A theorem proved for every metric space (`[MetricSpace X R]`) or every
  topological space (`[TopologicalSpace X]`) applies to the line with
  nothing more said. Lean finds `MetricSpaces.RealLine`.
- A theorem about the line itself can use what the line is: `dist x y` is
  `abs (x - y)` by `rfl`, and "open" is the interval condition by
  `Iff.rfl`.

**Four things to keep in mind.**

1. *Holes underneath.* Lean accepts a proof that cites a lemma whose own
   proof is `sorry`. So a theorem on the line compiles today, and is only
   really proved when the holes below it are filled: the five axioms of
   `absolute_value_metric`, `isOpen_iff_ballOpen` of the line, `inter_mem`
   of `TopologicalSpaces.RealLine`, `isTopology` of `ofDist`, and the
   `abs`, `min` and order lemmas they cite. `scripts/proof_status.py`
   counts the `sorry`s in the source; it does not follow them through to
   what depends on them.
2. *Definitions come before theorems.* Balls, `MetricSpace.IsOpen`, closed
   sets, convergence, continuity and compactness are not written yet. Each
   is written when its step in the order of work is reached, and the
   theorems about it after that.
3. *Completeness.* The line is on `[OrderedField R]`, which also covers the
   rationals. The theorems that are true of the reals and false of the
   rationals (the least upper bound property, nested intervals,
   Bolzano–Weierstrass, Heine–Borel, the intermediate value theorem) are
   stated with `[CompleteOrderedField R]`. Nothing new is needed for them:
   a complete ordered field is an ordered field, so the same instance
   applies.
4. *One metric for each type.* `R` has this metric and no other. A book's
   example of a second metric on the reals (the discrete metric, say) is
   stated as a `Metric R R`, like `absolute_value_metric`, not as a second
   `MetricSpace R R`.

**Status:** answered.

### Q31. `rw` does not see through `0` to `Zero.zero`, or through any definition (8 December 2026)

**Asked.** Whether the laws could be written with Lean's `Zero.zero` and
`One.one`: "Like a * one = a and a + zero = a instead of the numbers?"
Then, on seeing that `rw` fails between the two spellings: "ohhhh. I did
not think lean would do this ... i thought it would resolve that down to
the types zero or one. Ok leave it be. Add a note so i don't forget because
i like abstractions".

**The trouble.** `0` is notation for `Zero.zero` and `1` for `One.one`
(Lean core's `Zero.toOfNat0` and `One.toOfNat1`). They are the same element:

```lean
example {X : Type u} [Zero X] : (0 : X) = Zero.zero := by rfl
```

Even so, a law written in one spelling does not rewrite a goal written in
the other. With a law `add_zero : ∀ a : X, a + Zero.zero = a` and the goal
`a + 0 = b`:

```lean
rw [IsAddZeroWord.add_zero]
```

```text
Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?a + Zero.zero
in the target expression
  a + 0 = b
```

The other direction fails the same way: the existing `add_zero` against a
goal written `a + Zero.zero = b`.

**The rule to remember.** `rw` looks for the left side of the law as it is
written. It does not unfold notation or definitions to make a match.
`exact` does unfold them. So a statement made through an abstraction is
accepted by `exact` and is not found by `rw`.

The same thing happens with a law stated for a general operation. With
`hid : (addition X).IsRightIdentity 0` and the goal `a + 0 = b`, `rw [hid]`
fails with "Did not find an occurrence of the pattern `addition X ?a 0`".

**Ways through, each compiled on 8 December 2026.** The tests are kept in
[RewriteSpelling.lean](../../../architecture/sketches/RewriteSpelling.lean),
with each failure written as `fail_if_success`.

| What to do | Code |
| --- | --- |
| Restate the law in the goal's spelling, then rewrite | `have h0 : a + 0 = a := hid a` then `rw [h0]` |
| Restate the goal in the law's spelling, then rewrite | `change a + Zero.zero = b` then `rw [IsAddZeroWord.add_zero]` |
| Use `exact` when the law closes the goal as it stands | `exact hid a` |
| `erw`, which unfolds more than `rw` | `erw [IsAddZeroWord.add_zero]` |

The first row is the one to prefer: `have` states in the goal's own words
what the abstraction says here, and `exact` inside it does the unfolding.

**What it means for abstractions.** An abstraction is free in statements
and in `exact`. It has a cost wherever `rw` is used. So the laws that
proofs rewrite with (`add_zero`, `mul_one`, ...) stay written with `+`, `*`,
`0` and `1`, and a general statement such as `(addition X).IsIdentity 0` is
joined to them by a theorem (`isAddZero_iff`). The design is in
[algebra-moves-and-certificates.md](../../../architecture/algebra-moves-and-certificates.md),
Part 1b.

**Status:** answered. Decided by William: "leave it be", the laws keep `0`
and `1`.

### Q32. Why `TopologicalSpaces.RealLine` is marked `@[reducible]` (8 December 2026)

**Asked.** After a full build showed the warning again: "I leav this to
you. I do not understand: TopologicalSpace.lean:38: Lean asks for
TopologicalSpaces.RealLine to be marked @[reducible], because it is a
definition whose type is a class." The warning was first met in Q18,
item 3, and mentioned in Q20, Q27 and Q28.

**The warning.**

```text
Definition `Aim.TopologicalSpaces.RealLine` of class type must be marked
with `@[reducible]` or `@[implicit_reducible]`
```

**What it means, in three steps.**

1. *A class is looked up by Lean itself.* `TopologicalSpace R` is a class.
   When a statement says `[TopologicalSpace R]`, or uses
   `TopologicalSpace.IsOpen`, Lean searches for the topology and nobody
   writes it out.
2. *A `def` is sealed during that search.* `RealLine` is written with
   `def`. In ordinary proving (`exact`, `rfl`) Lean opens a `def` and looks
   at what it says. During the search for a class it works in a stricter
   setting and does not open an ordinary `def`: it sees only the name
   `RealLine`.
3. *So two things that are equal can look different.* The topology of the
   line reaches Lean through the metric space, as `RealLine`. If Lean has
   to compare that with the set of open sets written out, and `RealLine` is
   sealed, the comparison fails although the two are the same. The warning
   is Lean saying: this definition is a value of a class, it will take part
   in these searches, so let me look inside it.

`@[reducible]` is the permission. It says: this name is only an
abbreviation; open it whenever you meet it. It changes nothing in the
mathematics and nothing in the proofs already written.

**Checked.** Before and after the change, this statement was run in the
stricter setting (`with_reducible_and_instances rfl`):

```lean
example {R : Type u} [OrderedField R] :
    (TopologicalSpaces.RealLine : TopologicalSpace R).opens =
      { U : Set R | ∀ x, x ∈ U →
        ∃ a b : R, StrictlyBetween a x b ∧ Set.Ioo a b ⊆ U } := by
  with_reducible_and_instances rfl
```

| | `with_reducible_and_instances rfl` | plain `rfl` |
| --- | --- | --- |
| `def` | fails: "The left-hand side `TopologicalSpace.opens` is not definitionally equal to the right-hand side" | works |
| `@[reducible] def` | works | works |

**Why not `instance`.** An `instance` would also remove the warning. It
would also give `R` two routes to a topology: this one directly, and the
one through its metric space. Q27 proposed that the line gets its topology
from the metric space, and `MetricSpaces.RealLine` was then written that
way, so `RealLine` stays a `def` that the metric space names by hand.

**The same pattern elsewhere.** `TopologicalSpace.ofDist` in
`Aim/MetricSpaces/Spaces/MetricSpaces.lean` is `@[reducible] def` for the
same reason. Rule of thumb: a `def` whose result is a class
(`TopologicalSpace …`, `MetricSpace …`) is either an `instance` or
`@[reducible]`.

**It is the opposite side of Q31.** There `rw` would not look inside a
definition. Here the class search will not either. In both cases `exact`
and plain `rfl` do look inside, which is why nothing had failed yet.

**Done.** William left the change to Claude. `@[reducible]` and a
docstring were added to `TopologicalSpaces.RealLine` in
`Aim/Topology/TopologicalSpaces/TopologicalSpace.lean`. `lake build`
succeeds (192 jobs) and the warning is gone.

**Status:** settled.

### Q33. Fighting `<`, `≤`, `abs`, `min` and `max`: do the lemmas exist, and in the right places? (8 December 2026)

**Asked.** After adding `Metric.dist_pos_of_ne` and `Metric.dist_pos`: "in
analysis I can see myself fighting <,<= abs min max, etc... We have Metric,
Interval, MetricSpace, OrderedSet, Dense Ordered sets, Sets themselves. To
verify if the proper lemmas, at the proper locations exist to make analysis
easy." A proposal from another AI was looked at as an opinion only; nothing
here is taken from it.

**The two helpers.** Both compile and both are proved.

- `Metric.dist_pos` is an `↔`. By the project's naming rule it is
  `dist_pos_iff`. Mathlib's name is `dist_pos`, one of its irregular ones.
- `Metric.dist_pos` cites `ne_of_gt`, which is still a hole in
  `Aim/OrderTheory/Preorder.lean`. `Metric.dist_pos_of_ne` rests on no hole.
- They are stated for a `Metric` (the structure). A theorem of analysis is
  stated with `[MetricSpace X R]` and `dist x y`, and these lemmas do not
  reach it. In the line's proof they work only because the radius was
  written with `absolute_value_metric.dist`.
- `Metric.dist_nonneg` is written `dist x y >= 0`; the class and the
  project's rule write `0 ≤ dist x y`.

**What exists.** Counted on 8 December 2026 with a script over the source
(a statement is "proved" when its body has no `sorry`):

| File | Stated | Proved |
| --- | --- | --- |
| `OrderTheory/Preorder.lean` | 15 | 9 |
| `OrderTheory/PartialOrder.lean` | 6 | 5 |
| `OrderTheory/TotalOrder.lean` | 10 | 5 |
| `OrderTheory/MinMax.lean` | 11 | 11 |
| `OrderTheory/MinMaxComparisons.lean` | 12 | 0 |
| `OrderTheory/Intervals.lean` | 13 | 1 |
| `OrderTheory/Between.lean` | 3 | 0 |
| `Algebra/Theorems/AbsoluteValue.lean` | 24 | 3 |
| `Algebra/Theorems/OrderedField/` (nine files) | 94 | 6 |
| `MetricSpaces/Metric/Metric.lean` | 2 | 2 |

So most of what analysis cites is already stated and in a sensible place,
and most of it is open. A proof that cites a hole compiles; the trouble is
finding the lemma, and crossing from one vocabulary to another.

**Already stated, and easy to miss.**

| Need | Lemma | Where | State |
| --- | --- | --- | --- |
| `abs (x - y) < ε` as two inequalities | `abs_sub_lt_iff` | `AbsoluteValue.lean` | open |
| `a < min b c` | `lt_min`, `lt_min_iff` | `MinMaxComparisons.lean` | open |
| `0 < a - b` | `sub_pos` | `OrderedField/Subtraction.lean` | open |
| `a < a + b` for `0 < b` | `lt_add_of_pos_right` | `OrderedField/AdditionSigns.lean` | open |
| move a term across `<` | `lt_sub_iff_add_lt`, `sub_lt_iff_lt_add` | `OrderedField/Subtraction.lean` | open |
| membership in `(a, b)` | `Set.mem_Ioo_iff` | `Intervals.lean` | open |

**Not stated anywhere under `Aim/`** (checked by search; each statement
compiled in a scratch file):

| Statement | Belongs in | Why |
| --- | --- | --- |
| `Ioo_subset_Ioo : c ≤ a → b ≤ d → Ioo a b ⊆ Ioo c d` | `OrderTheory/Intervals.lean` | order only |
| `sub_lt_self : 0 < b → a - b < a` | `OrderedField/Subtraction.lean` | the twin of `lt_add_of_pos_right` |
| `le_sub_iff_add_le : a ≤ c - b ↔ a + b ≤ c`, `sub_le_iff_le_add` | `OrderedField/Subtraction.lean` | only the `<` forms are stated |
| `a < x → x < b → ∃ r, 0 < r ∧ Ioo (x - r) (x + r) ⊆ Ioo a b` | a new file for intervals in an ordered field | needs intervals and subtraction together |
| `dist_pos_of_ne`, `dist_pos_iff` for `[MetricSpace X R]` | `MetricSpaces/Spaces/` | where analysis is stated |
| `dist x y = abs (x - y)` on the line | beside `MetricSpaces.RealLine` | true by `rfl`, and `rw` needs it by name (Q31) |
| short names `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc` for a field | `Algebra/Theorems/Operation.lean` | today a field proof writes `IsAddComm.add_comm`; the name `add_comm` belongs to the natural numbers |

**The idea that removes the fighting: one named lemma for each crossing.**
A proof about the line moves between four vocabularies. Each crossing gets
one lemma, used once, and the rest of the proof stays in one vocabulary.

| From | To | The lemma |
| --- | --- | --- |
| `dist x y` on the line | `abs (x - y)` | `dist_eq_abs_sub` (missing) |
| `abs (y - x) < r` | `x - r < y ∧ y < x + r` | `abs_sub_lt_iff` (stated) |
| two inequalities | `y ∈ Ioo (x - r) (x + r)` | `Set.mem_Ioo_iff` (stated) |
| a small interval | a larger interval | `Ioo_subset_Ioo` (missing) |

The Q31 trouble shows here: with `h : dist y x < r` on the line,
`rw [abs_sub_lt_iff] at h` fails, and after `rw [dist_eq_abs_sub] at h` it
works. This was compiled.

**Checked.** With the missing statements left open, both directions of
`isOpen_iff_ballOpen` for the line were proved in a scratch file, each in
about ten lines. So the list is enough. The proof is not copied here: it is
William's exercise.

**The radius.** The proof in progress takes the radius
`min (dist b x) (dist a x)`. Its positivity is easy, by `dist_pos_of_ne`.
The second half then has to turn `abs (b - x)` back into `b - x`. The radius
`min (x - a) (b - x)` has no `abs` in it: its positivity is `lt_min` with
`sub_pos`, and the second half is `min_le_left` and `min_le_right`.

**Status:** answered. Nothing was written under `Aim/`; which of the missing
statements to add is William's to decide.

### Q34. A toolkit for "given an interval, find a radius" (8 December 2026)

**Said.** "This all started because the pain in dealing with the situation
of given an interval find a radius > 0, I wanted a Theorem that would handle
things like that for ball, neighborhoods, subsets, intervals in a metric
space. Because we were thunk fron intervals to abs, to min max to metrics
to lt le, ne And it was frustrating. I knew how to prove the prove. But
getting it into lean took a long time, because I need time to memorize the
naming and such in lean and where things are. I was thinking if i was
programming I would make a toolkit on the top things that are painful or
slow me down."

**The trouble.** Not the mathematics. One step of the argument ("take a
radius small enough") costs a descent through five vocabularies in Lean,
and each one has its own lemma names to recall.

**The answer: state that step once, at the level it is thought.** A toolkit
theorem takes what the argument has (a point inside an interval, a point
inside a ball, two radii) and returns what the argument wants (a positive
radius and a containment). The descent into `abs`, `min` and `<` happens
once, inside the toolkit's proof, and never again in a proof that uses it.

**Draft, compiled in a scratch file with each statement left open.** It
needs one definition, `ball x r := {y | dist x y < r}`, which is step 9 of
the order of work and is not written.

In any metric space:

| Name | Has | Gives |
| --- | --- | --- |
| `mem_ball_iff` | | `y ∈ ball x r ↔ dist x y < r` |
| `mem_ball_self` | `0 < r` | `x ∈ ball x r` |
| `ball_subset_ball` | `r ≤ s` | `ball x r ⊆ ball x s` |
| `exists_pos_ball_subset_ball` | `y ∈ ball x r` | `∃ s, 0 < s ∧ ball y s ⊆ ball x r` |
| `exists_pos_ball_subset_inter` | `0 < r`, `0 < s` | `∃ t, 0 < t ∧ ball x t ⊆ ball x r ∩ ball x s` |
| `exists_pos_forall_mem_ball_notMem_ball` | `x ≠ y` | a radius at which the two balls do not meet |
| `dist_lt_of_lt_half_of_lt_half` | `dist x y < ε / 2`, `dist y z < ε / 2` | `dist x z < ε` |

On the line:

| Name | Has | Gives |
| --- | --- | --- |
| `ball_eq_Ioo` | | `ball x r = Ioo (x - r) (x + r)` |
| `exists_pos_ball_subset_Ioo` | `a < x`, `x < b` | `∃ r, 0 < r ∧ ball x r ⊆ Ioo a b` |
| `exists_Ioo_subset_ball` | `0 < r` | `∃ a b, a < x ∧ x < b ∧ Ioo a b ⊆ ball x r` |
| `exists_pos_ball_subset_Ioi` | `a < x` | `∃ r, 0 < r ∧ ball x r ⊆ Ioi a` |
| `exists_pos_ball_subset_Iio` | `x < b` | `∃ r, 0 < r ∧ ball x r ⊆ Iio b` |

**The naming pattern**, so that a name can be worked out and not recalled:
a theorem that returns a radius is `exists_pos_ball_subset_<target>`; one
that returns an interval is `exists_Ioo_subset_<target>`.

**Checked.** With these twelve statements open, each half of the line's
`isOpen_iff_ballOpen` compiled in a scratch file in three or four lines:
unpack the hypothesis, call one toolkit theorem, and finish with
`Set.subset_trans`.

**Not decided.** Whether the toolkit is written, where it lives, and who
proves it. Citing an open statement compiles, so the toolkit helps from the
day its statements exist; its proofs can follow.

**Status:** draft only. Nothing was written under `Aim/`.

### Q35. What are point functions and pointlike functions? (8 December 2026)

**His words.** "Point and PointLiek are from O Searcoid - Metric Spaces
chapter 1.2 - i have never seen them before so i was isolating them".

**What went wrong first.** Claude read the file name `MetricPointLike.lean`
as "the kinds of point a subset has" (interior, boundary, limit, isolated)
and wrote that into the docstring. That reading was a guess and it was
wrong. The docstring is now written from the book.

**What the book says.** Ó Searcóid, *Metric Spaces*, section 1.2, pages 8
to 10.

* A metric takes two elements. The point function at `z` takes one: it
  sends `x` to the distance from `z` to `x` (Definition 1.2.1).
* Two elements with the same point function are equal (Theorem 1.2.2). The
  proof is one line: the distance from `z` to `w` is the value at `w` of
  the point function at `z`, which is the value at `w` of the point
  function at `w`, which is `0`.
* The point function `p` at `z` satisfies
  `p b - p a ≤ dist a b ≤ p b + p a` for all `a` and `b`, and `p z = 0`
  (Theorem 1.2.4). The two inequalities are the triangle inequality read
  two ways.
* A pointlike function is any function with values that are not negative
  and with those two inequalities (Definition 1.2.5). It need not take the
  value `0`.
* A pointlike function that does take the value `0` is a point function,
  and of one element only (Theorem 1.2.6).

**Why the book wants them.** Section 1.5 (Theorem 1.5.1, page 13) takes
the set of all pointlike functions on `X` and makes it a metric space: the
distance from `u` to `v` is the supremum of `|u x - v x|` over `x`. The
point functions sit inside it, and sending `z` to its point function is an
isometry, so the larger space holds an isometric copy of `X`. This is where
sections 1.2 and 1.4 meet. Claude's gloss, not the book's words: a
pointlike function that never takes the value `0` acts like the distance to
a point that is missing from `X`.

**Files.** `MetricPointLike.lean` is for section 1.2 and
`MetricIsometries.lean` for section 1.4 (Definition 1.4.1, page 11). Each
has a docstring and no declarations.

### Q36. Must the addition of the natural numbers be declared an addition, with its laws? (8 December 2026)

**His words.** "Don't we have to declare NaturalNumberAddition to be an
addition and have commutativity, assoc and the expected operations?"

**Answer.** Yes, and for `+` it is already done. Nothing is named
`NaturalNumberAddition`; the declaring is in three places.

1. *It is an addition.* The contract `NaturalNumbers N` extends `Add N`
   (`Interface/NaturalNumbers.lean`). That one word is the declaration: the
   construction's operation is the `+` of `N`. So `addition N` exists for
   every system of natural numbers with no further line.
2. *Each law, one at a time.* In `Theorems/Addition.lean` each theorem is
   followed by the instance that names it as a law: `zero_add` then
   `IsZeroAdd N`, `add_assoc` then `IsAddAssoc N`, `add_comm` then
   `IsAddComm N`, and the two cancellation laws. `IsAddZero N` comes from
   the contract's own equation `a + 0 = a`.
3. *The bundle.* `Satisfies/AddCancelCommMonoid.lean` is one instance with
   an empty body, because every field is already an instance.

The general laws need no declaration of their own. The joining theorems
turn each instance into the general law:

```lean
theorem nat_addition_commutative {N : Type u} [NaturalNumbers N] :
    (addition N).Commutative := by
  exact isAddComm_iff.mp inferInstance
```

**Checked** in a scratch file: `(addition N).Associative`,
`(addition N).Commutative`, `(addition N).IsIdentity 0` and
`(addition N).toRelation.Total` for any `[NaturalNumbers N]`, the same for
`LeanNat`, and `#print axioms` reports no axioms for the first three, so
they do not rest on a `sorry`.

**A construction declares nothing.** `LeanNat` and `Zermelo` each have one
certificate, `instance : NaturalNumbers …`. The laws are proved from the
contract, once, and reach every construction through that certificate.

**What is not declared: multiplication.** The contract extends `Mul N`, so
`multiplication N` exists, and `IsMulZero N` comes from the contract. The
other seven laws have no theorem and no instance: `IsMulAssoc`,
`IsMulComm`, `IsOneMul`, `IsMulOne`, `IsZeroMul`, `IsMulAdd`, `IsAddMul`.
So there is no `CommSemiring N`. There is no `Theorems/Multiplication.lean`
file. NAT-001 in `TODO.md` holds this back on purpose: it is written when a
later subject needs it or when the user returns to it.

### Q37. Can the general laws of the natural numbers' addition be in one file? (8 December 2026)

**His words.** "Can we put all of these in A NaturalNumberAddition.lean
… that way there is just 1 file that has them?"

**Answer.** Yes, and it is written:
`Aim/NumberSystems/NaturalNumbers/Satisfies/NaturalNumberAddition.lean`.
It is in `Satisfies/` because each statement says that the contract
satisfies something, like the two certificates already there.

| Name | Statement |
|---|---|
| `NaturalNumbers.addition_associative` | `(addition N).Associative` |
| `NaturalNumbers.addition_commutative` | `(addition N).Commutative` |
| `NaturalNumbers.addition_isLeftIdentity_zero` | `(addition N).IsLeftIdentity 0` |
| `NaturalNumbers.addition_isRightIdentity_zero` | `(addition N).IsRightIdentity 0` |
| `NaturalNumbers.addition_isIdentity_zero` | `(addition N).IsIdentity 0` |
| `NaturalNumbers.addition_hasIdentity` | `(addition N).HasIdentity` |
| `NaturalNumbers.addition_toRelation_total` | `(addition N).toRelation.Total` |
| `NaturalNumbers.addition_toRelation_singleValued` | `(addition N).toRelation.SingleValued` |

**The names.** The scratch name was `nat_addition_commutative`. In the file
the theorem is `addition_commutative` inside `namespace NaturalNumbers`, as
`add_comm` is, so its full name is `NaturalNumbers.addition_commutative`.
The name reads off the statement from left to right.

**What the file does not do.** It proves nothing new. The proofs that
matter are still `add_assoc`, `add_comm` and `zero_add` in
`Theorems/Addition.lean`; this file only says the same facts in the
general words. Cancellation is absent because `BinaryOperation` has no
cancellation law yet.

### Q38. What rework was planned for the algebra structures? (8 December 2026)

**His words.** "Now we only have the lower end of algebra structures i
think. What was the rework we planned for them?"

**He is right about the lower end.** `Aim/Algebra/Structures/` has the
bundles up to a commutative semiring and then jumps to a field.

| Rung | Bundle |
|---|---|
| semigroup, monoid, commutative monoid | `AddSemigroup`, `AddMonoid`, `AddCommMonoid`; `Semigroup`, `Monoid`, `CommMonoid` |
| commutative monoid with cancellation | `AddCancelCommMonoid` |
| group, abelian group | none |
| semiring | `CommSemiring` only |
| ring, commutative ring, integral domain | none |
| field | `Field`, which lists its laws and extends no bundle |
| ordered bundle below an ordered field | none |
| ordered field, complete ordered field | `OrderedField`, `CompleteOrderedField` |

**Where the plan is.** Three places, and none of it is decided by him:
`architecture/algebra-moves-and-certificates.md` Part 3 ("A small
reorganization of the algebra"), `Aim/Algebra/ERRATA.md` (findings E-01 to
E-04), and ALG-001 in `TODO.md` ("What is missing" and "Gaps the audit
found"). Part 3 says of itself that it is Claude's recommendation.

**The rework, in the order the note gives.**

1. Add the missing bundles, each by `extends`: group, abelian group, ring,
   commutative ring, integral domain, and an ordered bundle under
   `OrderedField` (`CommSemiring`, `TotalOrder`, `IsAddLEAddRight`,
   `IsMulPos`). Each is added when a number system or a lemma first needs
   it.
2. Finish E-01 for multiplication: `mul_one`, `add_mul` and the like ask
   only for their own law, as was done for addition.
3. Refile lemmas at the laws they use (E-02), one at a time, when each is
   proved. Every lemma in `Theorems/OrderedField/` asks for an ordered
   field, so the natural numbers and the integers cannot use it.
4. No folder is moved or renamed.

**Also listed as missing in ALG-001.** The multiplication certificate for
the natural numbers; the inverse laws on the other side (only `a + -a = 0`
and `a * a⁻¹ = 1` are classes); a field is not a declared instance of
`CommSemiring`, so a lemma proved for `CommSemiring` does not apply to a
field; the inverse and cancellation laws for a general operation.

**Proposed and not taken.** Project-owned `Add`, `Zero` and `One`; one
`Magma` with a field `op`; a new folder layout.

### Q39. The group bundles (8 December 2026)

**His words.** "Group bundles", chosen as the first part of the rework of
Q38.

**What was written.** `Aim/Algebra/Structures/Group.lean`:

```lean
class AddGroup (X : Type u)
    extends AddMonoid X, Neg X, IsAddNeg X, IsNegAdd X

class AddCommGroup (X : Type u)
    extends AddGroup X, AddCommMonoid X

class Group (X : Type u)
    extends Monoid X, Inv X, IsMulInv X, IsInvMul X

class CommGroup (X : Type u)
    extends Group X, CommMonoid X
```

Three law classes were needed and are in `Laws/Operation.lean`:
`IsNegAdd` (`-a + a = 0`), `IsMulInv` (`a * a⁻¹ = 1`) and `IsInvMul`
(`a⁻¹ * a = 1`).

**Why both sides of the inverse.** A monoid here has the identity on both
sides as two parents, so a group has the inverse on both sides as two
parents. A group that is not commutative needs both. In an abelian group
one side follows from the other, and `Theorems/Operation.lean` has the
instance, so a certificate proves one side.

**Why `IsMulInv` beside `IsMulInvCancel`.** `IsMulInvCancel` is the law of
a field: `a ≠ 0 → a * a⁻¹ = 1`. A group has no zero and asks the inverse of
every element. They are different statements, so they are two classes.

**Why an abelian group extends two bundles.** `AddCommGroup` extends
`AddGroup` and `AddCommMonoid`. Both contain `AddMonoid`. Lean keeps one
copy of the shared fields, so the monoid reached through the group and the
monoid reached through the commutative monoid are equal by `rfl`
(`tests/Algebra.lean` checks it). With `extends AddGroup X, IsAddComm X`
an abelian group would not be found as a commutative monoid.

**Checked.** A field is an abelian group under `+` with no law filled in:
`example {F : Type u} [Field F] : AddCommGroup F := { }`.

**Decided the same day.** Asked whether a field should be a declared
`AddCommGroup` instance, he said "Yes, declare it". The instance is in
`Aim/Algebra/Theorems/Field.lean`:

```lean
instance {F : Type u} [Field F] : AddCommGroup F :=
  { }
```

The body is empty because every law is already an instance. It is in
`Theorems/` and not in `Structures/` because two of the six laws, `a + 0 =
a` and `-a + a = 0`, are proved for a field in `Theorems/Operation.lean`.
A statement made for `[AddCommGroup X]` now applies to a field by `exact`
and by `rw`; `tests/Algebra.lean` checks both.

**Still for him to decide.**

* Whether an abelian group is declared a commutative monoid with
  cancellation.
* `Sub` for a group. A field defines `a - b` as `a + -b` itself; a second
  definition for a group would give a field two.

### Q40. Proving everything Ó Searcóid's Example 1.1.17 uses (8 December 2026)

**His words.** "I decided to prove all the theorems i used for searcoid
example 1.1.17 and it is running through the signs file".

**The example.** Ó Searcóid, *Metric Spaces*, Example 1.1.17, page 7: the
functions from `[0, 1]` to `[0, 1]`, with the distance from `f` to `g` the
supremum of `|f x - g x|`. His file is
`Aim/MetricSpaces/Metric/FunctionSupremumDistance.lean`. It takes bounded
functions from `[0, 1]` to `F`, which is wider than the book and is what
the supremum needs.

**Why it runs through `Signs.lean`.** The supremum exists only for a
nonempty set, so a point of `[0, 1]` is needed. The point `0` needs
`0 ≤ 1`, and `zero_le_one` is in `Signs.lean`.

**State of `Signs.lean` (compiles).** Written by him today: `mul_self_pos`,
`zero_lt_one`, `zero_le_one`. Each still rests on a hole: `#print axioms`
reports `sorryAx` for all three. The holes under them:

* `mul_pos_of_neg_of_neg` (used by `mul_self_pos`). It needs
  `neg_pos_of_neg` in `Negation.lean`, which is open; `neg_mul`, `mul_neg`
  and `neg_neg` are proved.
* `mul_self_nonneg` (used by `zero_lt_one` and `zero_le_one`). If its
  proof uses `le_of_eq`, that is open too, in `Preorder.lean`.

**Two shorter routes, checked in a scratch file.** The comment in the file
says `1` is the square `1 * 1`: `zero_lt_one` follows from `mul_self_pos`
at `a := 1` with no contradiction and without `mul_self_nonneg`. And
`zero_le_one` is `le_of_lt zero_lt_one`.

**What the example needs, by status** (`#print axioms`, 8 December 2026).

| Already proved | Open, with a hole of its own |
|---|---|
| `le_refl`, `le_trans`, `le_antisymm`, `le_of_lt`, `lt_of_le_of_ne` | `le_of_eq` |
| `add_le_add`, `add_le_add_left`, `add_le_add_right` | `Set.mem_Icc_iff` |
| `sub_self`, `sub_eq_zero_iff`, `sub_eq_add_neg` | `IsLUB.mem_upperBounds`, `IsLUB.le_of_mem_upperBounds`, `bddAbove_of_mem_upperBounds` |
| `neg_mul`, `mul_neg`, `neg_neg` | `IsLUB.unique` (and `IsGreatest.unique` under it) |
| `le_max_left`, `le_max_right`, `max_le`, `abs_eq_max` | `abs_nonneg`, `abs_zero`, `abs_eq_zero_iff`, `abs_neg`, `abs_sub_comm`, `abs_add_le` |
| | `le_abs_self`, `neg_le_abs_self`, `abs_le_iff` (under the `abs` lemmas) |
| | `mul_pos_of_neg_of_neg`, `mul_self_nonneg`, `neg_pos_of_neg` |

**Which hole of the example uses what.**

* `function_distance_values_has_lub`: completeness
  (`IsOrderComplete.exists_isLeastUpperBound`), a point of `[0, 1]`
  (`Set.mem_Icc_iff`, `le_refl`, `zero_le_one`), and a bound:
  `abs_add_le`, `abs_neg`, `add_le_add`.
* `dist_self`: `sub_self`, `abs_zero`, `IsLUB.unique`.
* `dist_nonneg`: `abs_nonneg`, `IsLUB.mem_upperBounds`, `le_trans`.
* `eq_of_dist_eq_zero`: `IsLUB.mem_upperBounds`, `abs_nonneg`,
  `le_antisymm`, `abs_eq_zero_iff`, `sub_eq_zero_iff`.
* `dist_triangle`: `abs_add_le`, `add_le_add`,
  `IsLUB.le_of_mem_upperBounds`.
* `dist_comm`: `abs_sub_comm`, `IsLUB.unique`.

**Two things to expect.**

* No lemma states `|a - b| ≤ |a - c| + |c - b|`. It comes from
  `abs_add_le` once `a - b` is rewritten as `(a - c) + (c - b)`.
* `dist_self` and `dist_comm` compare two values of `Classical.choose`.
  Rewriting inside `Classical.choose` fails; the way through is that both
  are least upper bounds of the same set, and `IsLUB.unique`.

### Q41. A lemma where a move would help: `mul_neg_of_pos_of_neg` (8 December 2026)

**His words.** "This lemma is one where moves would help :
mul_neg_of_pos_of_neg : my natural algebra skill says 0 < a so a pos so can
multiple inqualti multiply inequalit done."

**His reasoning is the proof.** From `b < 0`, multiply both sides by the
positive `a`: `a * b < a * 0`, and `a * 0 = 0`.

**The move has a name here.** It is "scale by a positive" in Part 2c of
`architecture/algebra-moves-and-certificates.md`. The lemma is in
`Aim/Algebra/Theorems/OrderedField/Multiplication.lean`, which `Signs.lean`
imports:

| Move | Lemma | Statement |
|---|---|---|
| scale by a positive, factor on the left | `mul_lt_mul_of_pos_left` | `a < b → 0 < c → c * a < c * b` |
| scale by a positive, factor on the right | `mul_lt_mul_of_pos_right` | `a < b → 0 < c → a * c < b * c` |
| scale by a negative, factor on the left | `mul_lt_mul_of_neg_left` | `a < b → c < 0 → c * b < c * a` |
| scale by a negative, factor on the right | `mul_lt_mul_of_neg_right` | `a < b → c < 0 → b * c < a * c` |

**In Lean, the move is one line and the tidy-up is one line.**

```lean
have h := mul_lt_mul_of_pos_left hb ha   -- h : a * b < a * 0
rw [mul_zero] at h                       -- h : a * b < 0
exact h
```

Checked in a scratch file. The other two sign lemmas go the same way:
`mul_neg_of_neg_of_pos` by `mul_lt_mul_of_pos_right` and `zero_mul`, and
`mul_pos_of_neg_of_neg` by `mul_lt_mul_of_neg_left` and `mul_zero`.

**What was missing was the name, not the mathematics.** The move exists as
a stated lemma. Nothing told him that "multiply the inequality by a
positive" is called `mul_lt_mul_of_pos_left`. This is the case the tag
`@[aim_move]` and the tactic `moves?` of the design note are for.

**The move is itself open.** All four scaling lemmas have a hole.
`mul_zero` and `zero_mul` are proved. So the three sign lemmas become
written, and stay unproved until the scaling lemmas are. Proving
`mul_lt_mul_of_pos_left` from the axiom `mul_pos` is where the fine steps
are: `0 < b - a` (`sub_pos`, open), `0 < c * (b - a)` (the axiom),
`c * (b - a) = c * b - c * a` (`mul_sub`, proved), and `sub_pos` back.

### Q42. `mul_neg_of_neg_of_pos`: which hypothesis goes where, and left or right (8 December 2026)

**What he sent.** His proof of `mul_neg_of_neg_of_pos`, with no words:

```lean
have h := mul_lt_mul_of_pos_left ha hb   -- h : a * b < a * (0 : F)
rw [mul_zero] at h                       -- h : a * b < (0 : F)
rw [IsMulComm.mul_comm]
exact h
```

**It compiles** (checked in a scratch file). The two comments are not what
Lean has. The states are:

| After | `h` | Goal |
|---|---|---|
| `have h := mul_lt_mul_of_pos_left ha hb` | `b * a < b * 0` | `a * b < 0` |
| `rw [mul_zero] at h` | `b * a < 0` | `a * b < 0` |
| `rw [IsMulComm.mul_comm]` | `b * a < 0` | `b * a < 0` |

**What went wrong first.** The file on disk had the three lines of Q41
pasted into this lemma: `mul_lt_mul_of_pos_left hb ha`. Q41 was for the
other lemma, `mul_neg_of_pos_of_neg`, where `ha : 0 < a` and `hb : b < 0`.
Here the roles are exchanged: `ha : a < 0` and `hb : 0 < b`. Lean said
"argument `ha` has type `a < 0` but is expected to have type `0 < ?`".

**How to read the scaling lemma.**

```lean
mul_lt_mul_of_pos_left  (hab : a < b) (hc : 0 < c) : c * a < c * b
mul_lt_mul_of_pos_right (hab : a < b) (hc : 0 < c) : a * c < b * c
```

* The inequality is the first argument and the positivity the second,
  always.
* `left` and `right` say on which side the positive factor is put.

In this lemma the positive element is `b` and the goal is `a * b < 0`, with
`b` on the right. So the move that lands on the goal is the right one:
`mul_lt_mul_of_pos_right ha hb : a * b < 0 * b`, then `zero_mul`. No
commuting is needed. His version puts `b` on the left and commutes after;
both are correct.

**The two lemma names differ by one swap.** `mul_neg_of_pos_of_neg` is
`0 < a → b < 0`, and `mul_neg_of_neg_of_pos` is `a < 0 → 0 < b`. The name
lists the hypotheses in order.

### Q43. `have gg := [IsMulInv.mul_inv] ha` in `mul_pos_of_neg_of_neg` (8 December 2026)

**What he sent.** The first line of his attempt, with no words:

```lean
have gg := [IsMulInv.mul_inv] ha
```

**Lean's two messages.** "Function expected at `[?m]` but this term has
type `List ?m`", and "`IsMulInv.mul_inv` has type
`∀ a, a * a⁻¹ = 1` of sort `Prop` but is expected to have type … of sort
`Type`".

**Two separate things are wrong.**

1. *The square brackets.* After `rw`, `[lemma]` is the list of rewrite
   rules. After `:=` it is a term, and there `[x]` is a list with one
   element. Lean then tries to apply a list to `ha`. To apply a lemma to a
   hypothesis there are no brackets: `have h := lemma ha`.
2. *The lemma.* `IsMulInv.mul_inv` says `a * a⁻¹ = 1`. `inv` there is the
   reciprocal `a⁻¹`, not "invert the inequality". It is the group law
   added today in Q39, and an ordered field does not have it, because `0`
   has no reciprocal.

**The move he wants.** Multiplying an inequality by a negative flips it.
That is "scale by a negative":

```lean
mul_lt_mul_of_neg_left (hab : a < b) (hc : c < 0) : c * b < c * a
```

The inequality is the first argument, the negative factor's hypothesis the
second, `left` puts the factor on the left, and the two sides come out
exchanged. Here the inequality is `hb : b < 0` and the negative factor is
`a`:

```lean
have h := mul_lt_mul_of_neg_left hb ha   -- h : a * 0 < a * b
```

The state was checked in a scratch file. The rest is as in Q41: `mul_zero`
turns `a * 0` into `0`.

**Names for the flip.** In the lemma names a flip is never written `inv`.
It shows as `of_neg` (or `of_nonpos`) in the name and as exchanged sides in
the statement.

### Q44. `mul_lt_mul_of_neg_right`: the move is the statement, so it has to be taken apart (8 December 2026)

**His words.** "Ok, here is another move worthy … this is multiply hab by
hc and the < filps".

**Yes, it is a move, and it is this lemma.** "Scale by a negative" in
Part 2c of the design note is `mul_lt_mul_of_neg_right`. In Q41 to Q43 the
move was used. Here it is the thing being proved, so "multiply and flip"
cannot be the step: it is the goal. The proof has to say why the sign
flips.

**Why it flips.** A negative `c` is minus a positive: `-c` is positive. So
scale by the positive `-c`, which does not flip, and then negate both
sides, which does.

| Step | Move | Lemma | State after |
|---|---|---|---|
| 1 | a negative has a positive negation | `neg_pos_of_neg hc` | `h1 : 0 < -c` |
| 2 | scale by a positive, on the right | `mul_lt_mul_of_pos_right hab h1` | `h2 : a * -c < b * -c` |
| 3 | pull the minus out of each product | `mul_neg`, twice | `h2 : -(a * c) < -(b * c)` |
| 4 | negate both sides, the order flips | `neg_lt_neg_iff (a * c) (b * c)`, left to right | `b * c < a * c` |

The four states were checked in a scratch file. Step 4 is where the flip
happens, and it is the only place.

**Status of the pieces.** `mul_neg` is proved. `neg_pos_of_neg`,
`mul_lt_mul_of_pos_right` and `neg_lt_neg_iff` have holes.

**The tower he is in, from the top down.**

1. The three sign lemmas of `Signs.lean`: one scaling move each (Q41 to
   Q43).
2. The four scaling lemmas of `Multiplication.lean`. The two negative ones
   go by the table above. The two positive ones go from the axiom
   `mul_pos`: `sub_pos`, the axiom, `mul_sub`, `sub_pos` back.
3. Under those: `sub_pos` in `Subtraction.lean`, and `neg_pos_of_neg` and
   `neg_lt_neg_iff` in `Negation.lean`. These come from adding to both
   sides of an inequality, which is proved (`add_lt_add_right`).

Proving from the bottom up means nothing cited is still open when it is
used.

### Q45. `mul_lt_mul_of_pos_left`, written by Claude at his request (8 December 2026)

**His words.** "Do this one: mul_lt_mul_of_pos_left".

**The proof**, in `Aim/Algebra/Theorems/OrderedField/Multiplication.lean`:

```lean
proposition mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hprod := IsMulPos.mul_pos c (b - a) hc hdiff
  rw [mul_sub] at hprod
  exact sub_pos.mp hprod
```

| After | State |
|---|---|
| `have hdiff` | `hdiff : 0 < b - a` |
| `have hprod` | `hprod : 0 < c * (b - a)` |
| `rw [mul_sub] at hprod` | `hprod : 0 < c * b - c * a` |
| `exact sub_pos.mp hprod` | done |

**The idea.** The only axiom about `*` and the order is `mul_pos`: a
product of two positive elements is positive. It speaks of positive
elements, not of two sides of an inequality. So turn the inequality into a
positive element (`sub_pos`), use the axiom, and turn back.

**Why `.mpr` then `.mp`.** `sub_pos : 0 < a - b ↔ b < a`. From `a < b` to
`0 < b - a` is right to left, `.mpr`. From `0 < c * b - c * a` to
`c * a < c * b` is left to right, `.mp`.

**Status.** The file builds. The proof is written and rests on `sub_pos`,
which is open in `Subtraction.lean`; `mul_sub` is proved.
`mul_lt_mul_of_pos_right` is the same proof with `sub_mul` in place of
`mul_sub`, and is still open.

### Q46. Getting `a ≤ x` out of `x ∈ Icc a b` (8 December 2026)

**His words.** "I have Icc a b, I have a x b I want to get a <= x as an
expression from the interval how do i do it", with this line and its
error:

```lean
have ff : a ≤ x := a ∈ Icc
```

"failed to synthesize instance of type class `Membership X (?m → ?m → Set ?m)`".

**What the line says.** After `:=` comes the evidence for the statement
before it. `a ∈ Icc` is not evidence; it is another statement. It is also
not the statement meant: `Icc` with no endpoints is a function, and Lean
finds no meaning for "`a` is a member of a function", which is the error.

**Where the evidence is.** It is the hypothesis, which at that point reads

```lean
hxIcc : x ∈ {x | a ≤ x ∧ x ≤ b}
```

Membership in a set-builder set is opened by one lemma, the same for every
set defined that way:

```lean
Set.mem_setOf_iff : x ∈ {y | p y} ↔ p x
```

```lean
rw [Set.mem_setOf_iff] at hxIcc   -- hxIcc : a ≤ x ∧ x ≤ b
have ff : a ≤ x := hxIcc.1
have gg : x ≤ b := hxIcc.2
```

`.1` and `.2` are the two halves of an "and". `obtain ⟨ff, gg⟩ := hxIcc`
names both at once. Checked in a scratch file.

**The other direction** is the same two rewrites on the goal: `rw [Icc]`,
`rw [Set.mem_setOf_iff]`, and the goal is the hypothesis.

**Shorter, once the long form is understood.** After `rw [Icc]` the whole
statement is an instance of the lemma: `exact Set.mem_setOf_iff`.

**The pattern, for every interval and every ball.** Unfold the name
(`rw [Icc]`), open the set-builder (`rw [Set.mem_setOf_iff]`), and what is
left is the defining condition.

### Q47. `by_cases` on the goal itself, and "what is not abs?" (8 December 2026)

**His words.** "what is not abs?", in `abs_of_nonneg`, after

```lean
by_cases habs : ((abs x) = x)
```

with the second case showing `habs : ¬abs x = x` and the goal
`abs x = x`.

**What `¬abs x = x` is.** It is `abs x ≠ x`: "the absolute value of `x` is
not `x`". It does not say what `abs x` is instead. It is the assumption
that the goal is false.

**Why this split cannot help.** The statement split on is the goal. In the
first case the hypothesis is the goal. In the second the hypothesis is the
goal's negation, and the goal is unchanged, so the work is the same as
before with one extra assumption. That is a proof by contradiction with
nothing yet to contradict.

**Split on what decides the value, not on the answer.** `abs` is defined
through `max`, and `max` is an `if`:

```lean
abs_eq_max : abs x = max x (-x)
max_def    : max a b = if a ≤ b then b else a
```

So what decides `abs x` is whether `x ≤ -x`. For this lemma no split is
needed at all, because `0 ≤ x` already settles it.

| Step | Lemma | Goal after |
|---|---|---|
| open `abs` | `rw [abs_eq_max]` | `max x (-x) = x` |
| the larger of two is the first when the second is at most it | `apply max_eq_left` | `-x ≤ x` |
| a nonnegative element has a nonpositive negation | `neg_nonpos_of_nonneg h` | gives `-x ≤ 0` |
| chain `-x ≤ 0` and `0 ≤ x` | `le_trans` | done |

Checked in a scratch file. `max_eq_left` and `le_trans` are proved;
`neg_nonpos_of_nonneg` is open in `Negation.lean`.

**The rule of thumb.** `by_cases` is for a question whose two answers each
give new information: `x ≤ -x` or not, `0 < a` or not, `a = 0` or not.
The goal is never such a question.

### Q48. `abs_zero`: two lines in, what is left (8 December 2026)

**What he sent.** With no words:

```lean
rw [abs]
apply max_eq_left
```

**Both lines are right.** The states:

| After | Goal |
|---|---|
| `rw [abs]` | `max 0 (-0) = 0` |
| `apply max_eq_left` | `-0 ≤ 0` |

**What is left.** `-0` is not `0` to Lean until it is told so. The lemma is
`neg_zero : -0 = 0`. After `rw [neg_zero]` the goal is `0 ≤ 0`, which is
`le_refl 0`. Checked in a scratch file.

**This one will be fully proved.** `max_eq_left`, `neg_zero` and `le_refl`
are all proved, so `abs_zero` will rest on no hole. It is the first of the
`abs` lemmas of Q40 to get there.

**`rw [abs]` and `rw [abs_eq_max]`.** Both open the definition here.
`abs_eq_max` is the named lemma for it and reads better in a proof.

### Q49. `abs_nonneg`: the rewrite chose a side of `max` before the case split (8 December 2026)

**What he sent.** With no words:

```lean
unfold abs
rw [max_eq_left]
by_cases hpos : 0 ≤ x
. exact hpos
. push_neg at hpos
  contradiction hpos
```

**What each line leaves.**

| After | Goals |
|---|---|
| `unfold abs` | `0 ≤ max x (-x)` |
| `rw [max_eq_left]` | `0 ≤ x`, and a second goal `-x ≤ x` |
| case `0 ≤ x` | closed by `exact hpos` |
| case `x < 0` | `0 ≤ x`, with `hpos : x < 0` |

**The trouble is line 2.** `max_eq_left` says `max a b = a` *when*
`b ≤ a`. Rewriting with it replaces `max x (-x)` by `x` and leaves the
condition `-x ≤ x` as a goal to pay later. That condition holds only when
`x` is not negative. So after line 2 the proof has already assumed the
first case. In the second case the goal is `0 ≤ x` with `x < 0` in hand:
it is false, and no tactic closes it.

**`contradiction`** takes no argument, and it closes a goal only when two
hypotheses plainly clash (`h` and `¬h`, or `False`). Here nothing clashes:
`x < 0` is a real case, and the fault is the goal.

**The fix is the order.** Split first, then open `abs` in each case with
the lemma that fits the case:

| Case | Open `abs` with | Goal after | Closed by |
|---|---|---|---|
| `0 ≤ x` | `abs_of_nonneg hpos` | `0 ≤ x` | `hpos` |
| `x < 0` | `abs_of_neg hpos` | `0 ≤ -x` | `neg_pos_of_neg hpos`, then `le_of_lt` |

Checked in a scratch file. `abs_of_neg` and `neg_pos_of_neg` are open.

**The rule.** A lemma with a condition (`max_eq_left`, `abs_of_nonneg`)
is a choice of case. Use it after the case is known, not before.

### Q50. `hpos : 0 ≤ x`, goal `-x ≤ x` (8 December 2026)

**His words.** "what about this: hpos : 0 ≤ x ⊢ -x ≤ x".

**Go through `0`.** There is no single lemma for `-x ≤ x`. It is two facts
chained: `-x ≤ 0` and `0 ≤ x`.

```lean
have hneg : -x ≤ 0 := neg_nonpos_of_nonneg hpos
exact le_trans hneg hpos
```

Checked in a scratch file (the same two lines close `abs_of_nonneg` in
Q47). `le_trans` is proved; `neg_nonpos_of_nonneg` is open in
`Negation.lean`.

**The move.** When the two sides of `≤` have nothing in common, look for a
middle element both can be compared with. For a sign question the middle
element is `0`.

### Q51. A move he named: zero between `-a` and `a` (8 December 2026)

**His words.** "this would be on of those things that need a move lemma
zero between -a a. I suspect I will see that kind of thing a lot in
analysis".

**Half of it is stated already.**

| Form | Statement | Name | Where |
|---|---|---|---|
| strict | `0 < a → -a < a` | `neg_lt_self` | `Negation.lean`, open; number 33 in `WORK_ORDER.md` |
| not strict | `0 ≤ a → -a ≤ a` | `neg_le_self` | not stated |

The one he needed in Q50 is the second. Both names are Mathlib's and obey
the naming rule. Each is two steps: the sign of the negation, then a chain
through `0`. Both compiled with proofs in a scratch file; they rest on
`neg_nonpos_of_nonneg` and `neg_neg_of_pos`, which are open.

**Where it comes up in analysis.** Any symmetric bound: `-ε < ε` for the
interval of an absolute value, `-r < r` for a ball on the line,
`-M ≤ M` for a bounded function, and `-|x| ≤ |x|`.

**Recorded** as row 15 of table A in
`architecture/algebra-moves-and-certificates.md`, with his words as the
evidence.

**Added at his word** ("Yes, add it"): `neg_le_self` is in
`Aim/Algebra/Theorems/OrderedField/Negation.lean`, before `neg_lt_self`,
with its two-line proof. It rests on `neg_nonpos_of_nonneg`, which is
open. The goal of Q50 is now `exact neg_le_self hpos`.

**Also found.** `Aim/Algebra/Theorems/OrderedField/WORK_ORDER.md` lists the
open ordered-field lemmas in an order where each comes after the lemmas
its usual proof uses. It is the bottom-up order for the tower of Q44.

### Q52. `abs_nonneg` on disk: both bullets belong to the first case (8 December 2026)

**Found while building after `neg_le_self` was added.** The file stops at
`abs_nonneg` with "unsolved goals, case neg, `hpos : ¬0 ≤ x`,
`⊢ 0 ≤ abs x`". His proof at that moment:

```lean
by_cases hpos : 0 ≤ x
unfold abs
rw [max_eq_left]
. -- pos
  exact hpos
. -- neg
  have hneg : -x ≤ 0 := neg_nonpos_of_nonneg hpos
  exact le_trans hneg hpos
```

**What the two bullets are.** After `by_cases` there are two goals. The
lines `unfold abs` and `rw [max_eq_left]` are not under a bullet, so they
act on the first goal only, the case `0 ≤ x`. The rewrite leaves two goals
of that one case: `0 ≤ x`, and the condition `-x ≤ x`. The bullet marked
"pos" closes the first and the bullet marked "neg" closes the second. Both
are right, and the whole case `0 ≤ x` is finished.

**What is missing.** The second goal of `by_cases`, the case `¬0 ≤ x`, has
no proof yet. That is the error.

**Layout that shows it.** One bullet for each case of `by_cases`, and the
two goals of the rewrite indented inside the first:

```lean
by_cases hpos : 0 ≤ x
. -- case 0 ≤ x
  unfold abs
  rw [max_eq_left]
  . exact hpos
  . exact neg_le_self hpos
. -- case ¬ 0 ≤ x
  sorry
```

The second case goes as in Q49: `push_neg at hpos`, open `abs` with
`abs_of_neg hpos`, and `0 ≤ -x` from `neg_pos_of_neg hpos` and `le_of_lt`.

### Q53. `neg_lt_neg`: from `≤` to `<` (8 December 2026)

**What he sent.** With no words:

```lean
have hlte := le_of_lt h            -- hlte : a ≤ b
have hneg := neg_le_neg hlte       -- hneg : -b ≤ -a
have hlt := lt_of_le_of_lt hlte h
```

**The first two lines are right** and give `hneg : -b ≤ -a`. The goal is
`-b < -a`: the same thing with `<`.

**The third line fails.** "argument `h` has type `a < b` but is expected
to have type `b < ?`". `lt_of_le_of_lt` chains two inequalities that meet
in the middle: `a ≤ b` and `b < c` give `a < c`. Here both arguments are
about the same pair `a`, `b`, so there is nothing to chain, and the result
would be about `a` and `b`, not about `-b` and `-a`.

**The gap between `≤` and `<` is "not equal".**

```lean
lt_of_le_of_ne (a b : F) : a ≤ b → a ≠ b → a < b
```

So what is missing is `-b ≠ -a`.

| Step | How | State |
|---|---|---|
| suppose they are equal | `intro heq` | `heq : -b = -a`, goal `False` |
| negate both sides | `congrArg (fun t => -t) heq` | `- -b = - -a` |
| remove the double negations | `rw [neg_neg, neg_neg]` | `b = a` |
| contradict `a < b` | `ne_of_lt h : a ≠ b` | done |

Then `exact lt_of_le_of_ne (-b) (-a) hneg hne`. Checked in a scratch file.
`lt_of_le_of_ne`, `ne_of_lt`, `le_of_lt` and `neg_neg` are proved;
`neg_le_neg` is open.

**This is the route of the design note.** Every strict lemma that has a
`≤` twin goes this way in three steps: the `≤` lemma, `≠` by undoing the
operation, then `lt_of_le_of_ne`.

### Q54. `IsLUB.le_of_mem_upperBounds`: his first analysis proof (8 December 2026)

**His words.** "Got to the first \"Analysis\" proof", with the finished
proof: unfold `IsLUB`, `IsLeast`, `upperBounds`, take `h.2`, unfold
`lowerBounds` and `IsLowerBound`, open the set-builder with
`Set.mem_setOf_iff`, apply to `b` and `hb`.

**It is fully proved.** `Aim/OrderTheory/Bounds.lean` builds, and
`#print axioms` reports only `propext` for it, which is a standard axiom
of Lean that `rw` with an `↔` uses; there is no `sorryAx`.
`IsLUB.mem_upperBounds`, just above it, reports no axioms at all.

**What the proof says in words.** A least upper bound of `S` is the least
element of the set of upper bounds. "Least element" has two halves: it is
in the set (`h.1`), and it is a lower bound of the set (`h.2`). A lower
bound of the upper bounds is at most each upper bound, and `b` is one.

**The same proof with a named lemma for the unfolding.** After
`have halower := h.2` the state is
`halower : a ∈ lowerBounds (upperBounds S)`. His own lemma
`mem_lowerBounds_iff` turns that into
`IsLowerBound (upperBounds S) a` in one rewrite, and then
`exact halower b hb`. Checked in a scratch file. The three unfolds do the
same work; the lemma says what the step is.

**What these two give Example 1.1.17.** `IsLUB.mem_upperBounds` is "every
`|f x - g x|` is at most the distance", used for `dist_nonneg` and
`eq_of_dist_eq_zero`. `IsLUB.le_of_mem_upperBounds` is "a bound for every
`|f x - g x|` is a bound for the distance", used for `dist_triangle`.

### Q55. What did the algebra refactor leave out? (8 December 2026)

**His words.** "I didn't expect doing this one metric space example to be
so long. but it will get better as opens decrease. I do still there was
something the algebra refactor that we forgot".

**The example, in numbers.** Of the 38 lemmas listed in Q40 for
Example 1.1.17, 15 were fully proved this morning and 26 are now
(`#print axioms`, after commit `18f9523`). The 12 still resting on a hole:
`zero_le_one`, `zero_lt_one`, `mul_self_nonneg`, `mul_self_pos`,
`mul_pos_of_neg_of_neg`, `neg_pos_of_neg`, `neg_pos`, `le_of_eq`,
`abs_nonneg`, `abs_le_iff`, `IsLUB.unique`, `bddAbove_of_mem_upperBounds`.

**What the refactor did today.** The general laws of a binary operation
with `addition` and `multiplication`; the natural numbers' addition stated
in those laws, in one file; the group bundles; a field as a declared
abelian group.

**What it did not do.** Checked against the design note, the errata and
ALG-001. Claude cannot tell which of these he has in mind.

| # | Left out | Where it is written down |
|---|---|---|
| 1 | The multiplication twin of everything done for addition on the natural numbers: seven laws, `CommSemiring N`, and a file like `NaturalNumberAddition.lean` for `*` | ALG-001; NAT-001 holds the theorems back |
| 2 | The same one-file statement for a field: its `+` and `*` in the general laws | his question of this morning, "having N or other system prove they belong" |
| 3 | A field as a declared `CommSemiring` and `AddCancelCommMonoid`; only `AddCommGroup` is declared | ALG-001, "two links do not hold" |
| 4 | Ring, commutative ring, integral domain | design note Part 3; `AGENTS.md` |
| 5 | An ordered bundle below `OrderedField` | ALG-001 gap 1; ALG-002 waits on it |
| 6 | Weakening a lemma when it is proved. Every lemma proved today still asks for `[OrderedField F]`. It cannot be done before row 5 exists | design note Part 3; errata E-02 |
| 7 | Short names for multiplication asking only for their law: `mul_one`, `add_mul`, and now `neg_add`, `inv_mul` | errata E-01 |
| 8 | Inverse and cancellation laws for a general operation | SET-001 track A |
| 9 | For `+` on the natural numbers, Landau's Theorem 4 (only one operation satisfies the two equations) and a non-example. The contract's docstring says the theorem "is proved about it"; nothing states it | design note Part 1 |
| 10 | The move tag and `moves?`; the five moves not stated | design note Part 2 |
| 11 | `Sub` for a group | Q39 |

**Claude's guess** at the forgotten one: row 1 or row 2, because his
question this morning named "Addition and Multiplication" and "N or other
system", and only addition on `N` was done.

### Q56. The forgotten piece: an ordered bundle below `OrderedField` (9 December 2026)

**His words.** "I think it was 5, because i kept getting lost in the source
tree but that was vs codes fault i think."

**What row 5 is.** No class joins `+` and `≤` below `OrderedField`. The
order ladder stops at `TotalOrder`, the algebra ladder at `CommSemiring`
and the groups, and `OrderedField` is the first class that has both. That
is ALG-001, gap 1.

**What the plan says.** An ordered bundle under `OrderedField` can be
written as `CommSemiring`, `TotalOrder`, `IsAddLEAddRight` and `IsMulPos`
(design note, Part 3). ALG-002, `abs` for the integers, waits on it. Until
it exists every ordered lemma asks for `[OrderedField F]`, so none of
today's proofs applies to the natural numbers or the integers.

**Not built.** He did not ask for it, and the rule is to prove what is
stated before building the next thing. The folders stay as they are
(`Theorems/OrderedField/` split by topic, ALG-003).

### Q57. Example 1.1.17: where it stands and how the proof goes (9 December 2026)

**His words.** "Lets talk about example 1.1.17".

**The book.** Ó Searcóid, *Metric Spaces*, Example 1.1.17, p. 7 (PDF 26),
read again today. `F` is the set of functions from `[0, 1]` to `[0, 1]`
and `s(f, g) = sup{|f(x) - g(x)| : x ∈ [0, 1]}`. His order: `s` is
symmetric with values in `R⊕`; `s(f, f) = 0`; `s(f, g) = 0` forces
`f(x) = g(x)` for every `x`; for the triangle inequality, the pointwise
inequality first, then each term is at most its supremum, then the bound
passes to the supremum (he cites B.6.6).

**One difference in the file.** The book's functions land in `[0, 1]`, so
they are bounded for free. `BoundedUnitIntervalFunction` allows any
bounded function into `F` and carries the bound as a hypothesis. It is
more general and costs one extra step in the existence proof.

**The whole example is two facts about a supremum, used six times.**
Neither is stated in the file yet.

| | Statement | From |
|---|---|---|
| A | for every `x`, `abs (f x - g x) ≤ function_supremum_distance f g` | `IsLUB.mem_upperBounds` |
| B | if `abs (f x - g x) ≤ b` for every `x`, then `function_supremum_distance f g ≤ b` | `IsLUB.le_of_mem_upperBounds` |

Both are the lemmas of Q54 with the set-builder opened. With A and B no
proof looks inside `Classical.choose`.

| Piece | Route | Needs besides A and B |
|---|---|---|
| the supremum exists | completeness; nonempty by the point `0`; bounded by `mf + mg` | `zero_le_one`, `abs (a - b) ≤ abs a + abs b` |
| `dist_self` | `≤ 0` by B, `0 ≤` by A at one point, `le_antisymm` | `sub_self`, `abs_zero`, a point of `[0, 1]` |
| `dist_nonneg` | `0 ≤ abs (..) ≤` the distance | `abs_nonneg`, a point of `[0, 1]` |
| `eq_of_dist_eq_zero` | A with the distance `0`, so each `abs (..) = 0` | `abs_nonneg`, `abs_eq_zero_iff`, `sub_eq_zero_iff`, `funext`, `Subtype.ext` |
| `dist_triangle` | B; pointwise inequality, then A twice | `abs (a - c) ≤ abs (a - b) + abs (b - c)`, `add_le_add` |
| `dist_comm` | B in each direction, `le_antisymm` | `abs_sub_comm` |

All seven compiled with proofs in scratch files (`Ex1117Routes.lean`,
`Ex1117Exists.lean`). `IsLUB.unique` is not needed after all; Q40 said it
was.

**Two statements are missing from `AbsoluteValue.lean`.** Both follow
from `abs_add_le`, which is fully proved, and both compiled fully proved
in scratch:

- `abs (a - c) ≤ abs (a - b) + abs (b - c)`, the three-point form;
- `abs (a - b) ≤ abs a + abs b`.

**What is still open underneath.** Four lemmas with their own hole carry
everything else: `neg_pos`, `neg_le_neg`, `sub_pos` (under `zero_le_one`)
and `abs_of_neg` (under `abs_nonneg`). The example needs the point `0` of
`[0, 1]`, and that is the only reason it needs `zero_le_one`.

### Q58. Domain and codomain on a function (9 December 2026)

**His words.** "The file is still super noisy. What would it look like if
we added domain and codomain to our Function?"

**Where the noise is.** `FunctionSupremumDistance.lean` has two subtypes
written out by hand: `UnitInterval F := {x : F // x ∈ Set.Icc 0 1}` and
`BoundedUnitIntervalFunction F := {f : UnitInterval F → F // BddAbove ..}`.
Every use then says `f.val x`.

**Our function today.** `Aim/Functions/Interface/Function.lean`: a
function from `X` to `Y` is Lean's `f : X → Y`, where `X` and `Y` are
types. A set cannot stand on either side of the arrow yet.

**Reading 1: the sets go in the arrow.** This is the coercion he decided
on 7 December 2026 for spaces (a set used as a type is the type of its
elements). It is not in `Aim/` yet. With it:

```lean
def unitInterval (F : Type v) [OrderedField F] : Set F := Set.Icc 0 1

def distance_values {F : Type v} [OrderedField F]
    (f g : unitInterval F → unitInterval F) : Set F :=
  {d | ∃ x : unitInterval F, d = abs ((f x : F) - g x)}
```

That is the book's sentence: "the set of functions from `[0, 1]` to
`[0, 1]`". What changes:

| | Now | With the sets in the arrow |
|---|---|---|
| the interval | a subtype written by hand | a set, `Set.Icc 0 1` |
| the function type | a subtype of functions with a bound | `unitInterval F → unitInterval F` |
| a value | `f.val x` | `f x`, read in `F` as `(f x : F)` |
| bounded above | a hypothesis carried by each function | automatic: every value is in `[0, 1]`, so `1 + 1` is a bound |
| `f = g` | `Subtype.ext`, then `funext` | `funext`, then `Subtype.ext` |
| goal display | `f.val x` | `↑(f x)` |

The codomain earns its place: the fact `0 ≤ f x ∧ f x ≤ 1` comes out of
`(f x).property` and `Set.mem_Icc_iff`. The existence of the supremum
compiled this way in a scratch file with no boundedness hypothesis.

**The display needs two lines.** With the bare coercion the InfoView
prints `{ x // x ∈ unitInterval F }` and `(f x).val`. Naming the element
type (`Elem S`) and marking it and `Subtype.val` with `@[coe]` gives
`↑(unitInterval F) → ↑(unitInterval F)` and `abs (↑(f x) - ↑(g x))`.
Checked in a scratch file.

**Cost.** It is the book's example and no longer the more general one:
bounded functions from `[0, 1]` into all of `F` are not covered. They
would be `unitInterval F → F` with a boundedness hypothesis, as now.

**Reading 2: a structure that stores `domain` and `codomain`.** The
textbook triple, with `toFun : X → Y` on the whole type and a proof that
the domain maps into the codomain. Two such objects can agree at every
point of the domain and still be different, because they differ off it
(compiled: `fun _ => 0` and `fun n => n` on the domain `{0}`). Then
`s(f, g) = 0` no longer gives `f = g`, which is axiom 3 of this example.
The file's own docstring names this hazard. Claude's recommendation is
reading 1.

**Where the coercion would live.** It uses only membership, so it may go
in a set interface file; it does not need `TypedSet.lean`. Not written.

### Q59. "This is a function restriction", and the example came too early (9 December 2026)

**His words.** "This is a function restriction. Domain \inter Icc 0 1. He
should have really kept this example for later after subspaces and such".

**What the book says a restriction is.** Ó Searcóid, Definition B.13.1,
p. 263 (PDF 279): `f` is a restriction of `g` when `dom(f) ⊆ dom(g)` and
`f(x) = g(x)` for all `x ∈ dom(f)`; then `f` is written `g|A` with
`A = dom(f)`. A function in the book has its own domain. The members of
`F` in Example 1.1.17 are the functions whose domain is `[0, 1]`. Each is
a restriction of many functions on `R`, but `F` is not made by
restricting.

**Why the difference matters here.** Two functions on `R` with the same
restriction to `[0, 1]` are at supremum distance `0` on `[0, 1]` and are
not equal. So the distance is a metric on the restricted functions and
not on the functions on `R`. In Lean, restriction is the map
`(F → F) → (↥S → F)`, and its target is the type of Q58, reading 1. The
two ideas use the same step: a set used as a type.

**He is right about the order, for the Lean.** In the book `[0, 1]` is a
set and a function from a set needs nothing. In Lean that sentence needs
the set-to-type step, and that is the step a metric subspace needs
(Definition 1.3.1, p. 10; step 11 of the order of work). The example is
its first consumer, two sections early.

**The book does come back to it.** Section 7.4, "Spaces of Bounded
Functions", p. 107 (PDF 124). Definition 7.4.1: `B(X, Y)` is the set of
bounded functions from a set `X` to a metric space `Y`. Theorem 7.4.2:
for `X` a non-empty set and `(Y, e)` a non-empty metric space,
`s(f, g) = sup{e(f(x), g(x)) : x ∈ X}` is a metric on `B(X, Y)`. The proof
is the proof of Example 1.1.17 with `e` in place of `|· - ·|`, plus a
first step that the supremum is finite.

**What that means for the file.** In Theorem 7.4.2 `X` is any set, so in
Lean it is a type and no subtype is needed for the domain. The distance
of `Y` replaces `abs (a - b)`, so the proof cites the metric axioms of
`Y` and the two supremum facts A and B of Q57, and no `abs` lemma.
`BoundedUnitIntervalFunction` is already halfway there: it is `B(X, Y)`
with `X` the unit interval and `Y` the line. Claude's reading, not a
decision.

**Not wasted.** The `abs` and order lemmas he proved make the line a
metric space, which is the `Y` of the theorem; A and B carry over as they
are.

### Q60. A function as a type, with a set for its domain (9 December 2026)

**His words.** "We have graph. But what we need Is Function as a type. Then
we can say the MetricSpace = Functions On the complete Ordered Field
intersect [0,1] to the complete_ordered_field. It would be nice if it new
it was bounded. But it isn't programming".

**It is already designed.** `architecture/relations-functions-maps.md`
(29 November 2026), level 3:

```lean
structure Map {X : Type u} {Y : Type v} (A : Set X) (B : Set Y) where
  toFun  : {x : X // x ∈ A} → Y
  mapsTo : ∀ x, toFun x ∈ B
```

| Level | Lean type | Knows |
|---|---|---|
| relation | `Relation X Y` | its pairs |
| bare function | `X → Y` | its rule; the domain and codomain are whole types |
| map | `Map A B` | its rule, its domain `A : Set X`, its codomain `B : Set Y` |

Only `graph` is written. The design says each deferred part waits for a
first consumer; this example is one.

**The example on it.** Compiled in a scratch file, statements only (the
five metric axioms and the existence of the supremum left open there):

```lean
def unitInterval (F : Type v) [OrderedField F] : Set F := Set.Icc 0 1

def distance_values {F : Type v} [OrderedField F]
    (f g : Map (unitInterval F) (unitInterval F)) : Set F :=
  {d | ∃ x, d = abs (f x - g x)}

noncomputable instance {F : Type v} [CompleteOrderedField F] :
    MetricSpace (Map (unitInterval F) (unitInterval F)) F where
  dist := supremum_distance
  ...
```

- `Map (unitInterval F) (unitInterval F)` is "the functions from `[0, 1]`
  to `[0, 1]`", a type, so it can be the carrier of `MetricSpace`.
- `f x` is a value in `F` with no coercion: only the domain is a subtype.
  The codomain is the proof `f.mapsTo x`, which gives
  `0 ≤ f x ∧ f x ≤ 1` through `Set.mem_Icc_iff`.
- After the instance the distance is `dist f g`.
- `Map.ext`: two maps of the same type that agree on `A` are equal.
  Nothing outside `A` is stored (the hazard of Q58, reading 2, is gone).
- "Functions from `[0, 1]` to the field" is `Map (unitInterval F) Set.univ`.

Against Q58, reading 1 (`↥A → ↥B`): the same information; `Map` keeps the
values in `Y`, so the arithmetic has no `↑`, and it is a named type.

**"It would be nice if it knew it was bounded."** It cannot, and that is
mathematics, not a limit of the language: a function from `[0, 1]` to the
field need not be bounded (`f 0 = 0`, `f x = 1/x` otherwise). Three ways
the fact becomes available:

| How | Where it lives | Book |
|---|---|---|
| the codomain is a bounded set | `f.mapsTo`, in the type `Map A B` | Example 1.1.17: functions into `[0, 1]` |
| the type is the bounded functions | a hypothesis carried with `f` | `B(X, Y)`, Definition 7.4.1 |
| a theorem proves it | continuity on a closed bounded interval | later |

His present file is the second row. The first row is the book's own
example, and there the type does know.

### Q61. "Two compact topological spaces and continuous maps between them" (9 December 2026)

**His words.** "This is where lean is so far ahead. This is 2 compact
topological spaces and a collection of continuous maps between them
pointwise".

**Where that is true, and where it is one step past the example.**

| | Functions | Why the supremum is finite | Where |
|---|---|---|---|
| Example 1.1.17 | all functions `[0, 1] → [0, 1]`; no continuity, no topology | the codomain is a bounded set | Ó Searcóid p. 7 |
| `B(X, Y)` | bounded functions from a set `X` to a metric space `Y` | boundedness is assumed | Definition 7.4.1, Theorem 7.4.2, p. 107 |
| `C(X, Y)` | continuous bounded functions between metric spaces, a metric subspace of `B(X, Y)` | boundedness is assumed, or follows when `X` is compact | Definition 8.9.1, p. 142 (PDF 159) |

His sentence is the third row. The example is the first: it uses neither
compactness nor continuity.

**Mathlib** (read in the copy under `validation/mathlib`):

- `BoundedContinuousFunction α β`, written `α →ᵇ β`, for a topological
  space `α` and a metric space `β`
  (`Topology/ContinuousMap/Bounded/Basic.lean`). The distance is the
  least bound, `sInf {C | 0 ≤ C ∧ ∀ x, dist (f x) (g x) ≤ C}`, and
  `dist_eq_iSup` says it is the supremum.
- `dist_le : dist f g ≤ C ↔ ∀ x, dist (f x) (g x) ≤ C`. This is facts A
  and B of Q57 in one statement.
- `C(α, β)` for a compact `α` gets its distance through
  `ContinuousMap.equivBoundedOfCompact`
  (`Topology/ContinuousMap/Compact.lean`). Only the domain has to be
  compact.

**"Pointwise".** The distance is the supremum of the pointwise distances.
Convergence in it is uniform convergence, which is stronger than
pointwise convergence; the book separates the two in section 7.7.

### Q62. What sections 1.2 to 1.5 need from functions (9 December 2026)

**His words.** "I think we may have to do this searcoid seems to use a lot
of maps in the first couple of pages as well as isometries and
sub/superspaces."

**Read today:** Ó Searcóid pp. 9 to 12 (PDF 28 to 31).

| Place | What the book writes | What it is in Lean | Needs |
|---|---|---|---|
| Def. 1.2.1 | the point function `x ↦ d(z, x)` on `X` | a bare function `X → R` | nothing new |
| Def. 1.2.1 | `δ(X)`, the set of all point functions | the range of `z ↦ δ_z`, a `Set (X → R)` | `range` of a function |
| Thm. 1.2.2 | `z ↦ δ_z` is bijective from `X` onto `δ(X)` | injective, and its range is `δ(X)` | `Injective`, `range` |
| Def. 1.2.5 | `u : X → R⊕` pointlike | `u : X → R` with `0 ≤ u a` | nothing new |
| Thm. 1.2.6 | `0 ∈ u(X)` | `0 ∈ range u` | `range` |
| Def. 1.3.1 | `X` a subset of `Y`, `d` a restriction of `e` | the metric space on `↥S` | a set used as a type |
| Def. 1.4.1 | `φ : X → Y` an isometry | a property of a bare function | nothing new |
| Def. 1.4.1 | `(φ(X), e)`, an isometric copy | the subspace on `↥(range φ)` | `range`, a set used as a type |
| after 1.4.1 | `φ⁻¹ : φ(X) → X` is an isometry | a function whose domain is a set | a set used as a type, or `Map` |
| Ex. 1.4.4 | `f : Z → X` injective induces a metric on `Z` | a bare function | `Injective` |
| 1.5 | the pointlike functions as a metric space | a set of functions used as a type | a set used as a type |

All of these compiled as statements in a scratch file (`Sec12to14.lean`),
proofs left open there.

**So "this" is three things, and the pages need them in this order.**

1. `range` and `Injective` for a bare function: stages 3 and 4 of
   `architecture/relations-functions-maps.md`. Neither is written
   (`Relation.range` is). By the decision of 3 December each is the
   relation's definition applied to `graph f`, with one theorem giving the
   textbook form.
2. A set used as a type: decided on 7 December, not written. Every
   subspace, `φ(X)` and section 1.5 need it.
3. `Map A B`: stage 5. Nothing on these four pages is impossible without
   it once 2 exists. It is the better type when both the domain and the
   codomain are sets and the values should stay in the ambient type
   (Example 1.1.17, `φ⁻¹ : φ(X) → X`, "bijective from `X` onto `δ(X)`").

**Claude's reading.** He is right that the function layer has to come
before these sections. Most of what they use is the bare function with
`range` and `Injective`, and the set as a type; `Map` is third.

### Q63. What the function file looks like (9 December 2026)

**His words.** "what does Function look like".

**A function is not a new type.** `f : X → Y` is Lean's function and `f x`
is its value (the docstring of `Aim/Functions/Interface/Function.lean`).
"Function" is a file of names for things about `f`. Today it has one:
`graph`.

**The pattern, from the decision of 3 December.** Each name is defined
once, on relations, and the function's name is that definition applied to
`graph f`. One theorem then gives the textbook form in terms of `f x`.

```lean
def range {X : Type u} {Y : Type v} (f : X → Y) : Set Y :=
  (graph f).range

theorem mem_range_iff {X : Type u} {Y : Type v} {f : X → Y} {y : Y} :
    y ∈ range f ↔ ∃ x : X, y = f x
```

| Name | On relations | Textbook form, the theorem |
|---|---|---|
| `range f` | `Relation.range`, written | `y ∈ range f ↔ ∃ x, y = f x` |
| `image f S` | `Relation.image`, not written | `y ∈ image f S ↔ ∃ x, x ∈ S ∧ y = f x` |
| `preimage f T` | `Relation.preimage`, not written | `x ∈ preimage f T ↔ f x ∈ T` |
| `Injective f` | `Relation.Injective`, not written | `Injective f ↔ ∀ a b, f a = f b → a = b` |
| `Surjective f` | `Relation.Surjective`, not written | `Surjective f ↔ ∀ y, ∃ x, y = f x` |
| `Bijective f` | | `Injective f ∧ Surjective f` |

All of it compiled with every proof in a scratch file
(`FunctionSketch.lean`); each theorem is a few lines through
`mem_graph_iff`, which he proved.

**In use, the relation never shows.** A proof starts with
`rw [injective_iff]` or `rw [mem_range_iff]` and continues with `f x`.

**Not in this file:** `fiber`, the properties relative to a set
(`MapsTo`, `InjOn`, ...), inverses, and `Map`. The design has them at
stages 3 to 7.

### Q64. Metric spaces parked; relations, then functions (9 December 2026)

**His words.** "I am leary of putting these in till we go through
functions. so lets unfortuneatly park metric spaces and transition to
relations then to functions. I still need to know these theorems
especially for higher up things. The main reading will be Axiomatic Set
Theory - suppes, Elements of Set Theory - Enderton, Introduction to
Relation Algebras - Givant (just a smidge of that one)".

**Recorded** in `TODO.md`: ANA-001 is parked with a revisit trigger, and
SET-001 has the direction and the reading. Nothing under `Aim/` was
written; the sketches of Q60, Q62 and Q63 stay in scratch.

**The books in the library.**

| Book | In the library | Where relations and functions are |
|---|---|---|
| Suppes, *Axiomatic Set Theory* | no | — |
| Enderton, *Elements of Set Theory* | yes | chapter 3, "Relations and Functions", pp. 35 to 65: ordered pairs 35, relations 39, n-ary relations 41, functions 42, infinite Cartesian products 54, equivalence relations 55, ordering relations 62 |
| Givant, *Introduction to Relation Algebras* | yes, as "Introduction to Relational Algebras" | chapter 1, "The calculus of relations", pp. 1 to 27; exercises from p. 28 |

Suppes, *Introduction to Logic*, is in the library (chapters 10 and 11,
"Relations" and "Functions"); it is a different book.
`Aim/Relations/READINGS.MD` said the same of *Axiomatic Set Theory* on
1 December.

**Where relations and functions stand in the repo.**

- Written on relations: `Relation`, `domain`, `range`, `converse`,
  `SingleValued`, `Total`, `TotalOn`.
- Written on functions: `graph`.
- Open proofs, five: `mem_converse_iff`, `converse_converse`,
  `totalOn_iff_subset_domain`, `totalOn_univ_iff` (relations), and the
  forward half of `total_and_singleValued_iff` (functions).
- Not written: composition, identity, image, preimage, restriction,
  `Injective`, the duality theorems, `IsFunctionGraph`, and stages 3 to 7
  of `architecture/relations-functions-maps.md`.

**Where to pick up.** The five open proofs come first (the rule of proving
what is stated before stating more). The reading for them is Enderton,
"Relations", from p. 39, and "Functions", from p. 42. The page numbers are
from the table of contents; the sections were not read today.

### Q65. Suppes, first theorem: the empty set is a relation (9 December 2026)

**His words.** "I really wanted to go through Suppes Axiomatic Set Theory
with you. We will have to make it work. First Theorem: The empty set is a
relation."

**The book.** Suppes, *Axiomatic Set Theory*, is not in the library and
not on the readings drive (searched `D:/Readings/Sources` by name). Claude
cannot read the page, so he gives the statement and Claude works from his
words. No page or theorem number is recorded until one is read.

**Why the theorem needs a definition first.** In a book where everything
is a set, "`A` is a relation" is a property: every element of `A` is an
ordered pair. The empty set has it because it has no element to fail the
test.

**In the project there are two readings.**

1. *The typed relation.* `Relation X Y` is `Set (X × Y)`, so every element
   is a pair by its type. "The empty set is a relation" is then the type
   check `(∅ : Relation X Y)`, and there is nothing to prove.
2. *Suppes' definition, over the ordered pair contract.*
   `OrderedPairInterface X Y P` says how pairs are formed in `P` and, in
   its own docstring, "does not say that every element of `P` is a pair".
   So a set of elements of `P` may or may not be a relation:

```lean
def IsRelation (X : Type u) (Y : Type v) {P : Type w} [OrderedPairInterface X Y P]
    (A : Set P) : Prop :=
  ∀ p : P, p ∈ A → ∃ x : X, ∃ y : Y, p = OrderedPairInterface.pair x y

theorem isRelation_empty (X : Type u) (Y : Type v) {P : Type w}
    [OrderedPairInterface X Y P] : IsRelation X Y (∅ : Set P)
```

Both compiled in a scratch file (`Suppes1.lean`). After `intro p hp` the
state is `hp : p ∈ ∅` with the goal `∃ x y, p = pair x y`; the lemma that
finishes is `Set.notMem_empty`, already proved. A set that is not a
relation also compiled: the set `{q}` for a `q` that is no pair.

**Claude's recommendation, not a decision.** Reading 2 for the theorems
that say "is a relation" (they are type checks in reading 1 and teach
nothing there), and the typed `Relation X Y` for the theorems about
domain, range, converse and composition, which have content in both.

### Q66. Every set has an identity relation (9 December 2026)

**His words.** "Yeah he kind of futzed that up. Let's start with. Every
set has an identity relation. S -> S st x =x". (The "is a relation"
theorems of Q65 are set aside.)

**In the design already.** `architecture/relations-functions-maps.md`
names it `Relation.id A`: "the pairs `(x, x)` with `x ∈ A`", of type
`Relation X X`, "the smallest equivalence on `A`". Not written.

**The definition and its membership lemma.**

```lean
def id {X : Type u} (A : Set X) : Relation X X :=
  {p | p.1 ∈ A ∧ p.2 = p.1}

theorem mem_id_iff {X : Type u} {A : Set X} {x y : X} :
    (x, y) ∈ Relation.id A ↔ x ∈ A ∧ y = x
```

**"Every set has one" in Lean.** In an axiomatic book existence has to be
proved, by separating the pairs out of `A × A`. Here the set-builder is
the existence, and `mem_id_iff` is the statement that it is the right set.
The sentence can still be stated, with uniqueness:

```lean
theorem exists_unique_identity {X : Type u} (A : Set X) :
    ∃ R : Relation X X, (∀ x y : X, (x, y) ∈ R ↔ x ∈ A ∧ y = x) ∧
      ∀ Q : Relation X X, (∀ x y : X, (x, y) ∈ Q ↔ x ∈ A ∧ y = x) → Q = R
```

Existence is the witness `Relation.id A` with `mem_id_iff`. Uniqueness is
`Set.ext`: after `intro p` the goal is `p ∈ Q ↔ p ∈ Relation.id A`, and
both sides rewrite to the same condition.

**First facts.** All compiled with proofs in a scratch file
(`IdRelation.lean`, under the name `idOn`), resting on no hole:

| Statement | Cites |
|---|---|
| `(Relation.id A).domain = A` | `mem_domain_iff`, `mem_id_iff` |
| `(Relation.id A).range = A` | `mem_range_iff`, `mem_id_iff` |
| `Relation.id A ⊆ A ×ˢ A` | `Set.mem_prod_iff` |
| `(Relation.id A).SingleValued` | `mem_id_iff` |
| `Relation.id Set.univ = graph id` | `mem_graph_iff`, `Set.mem_univ` |

Not tried: `(Relation.id A).converse = Relation.id A`, which waits on
`mem_converse_iff` (open).

**A hazard in the name.** Inside `namespace Aim.Relation` the bare word
`id` would mean this relation and no longer Lean's identity function, so
`graph id` written there needs `_root_.id`. The scratch file used `idOn`
to stay clear of it. The name is his to choose.

### Q67. The empty set, vacuously (9 December 2026)

**His words.** "The empty set theorem should now be able to vacuously
clear?"

**Yes.** With the identity relation in hand the statement is
`Relation.id ∅ = ∅`: the identity relation on the empty set is the empty
relation. Compiled in a scratch file (`IdEmpty.lean`), resting on no hole.

**Both directions end the same way.** After `apply Set.ext`, `intro p` and
`constructor`:

| Direction | What is in hand | Closed by |
|---|---|---|
| `p ∈ Relation.id ∅ → p ∈ ∅` | `mem_id_iff` gives `hp : p.1 ∈ ∅ ∧ p.2 = p.1` | `absurd hp.1 Set.notMem_empty` |
| `p ∈ ∅ → p ∈ Relation.id ∅` | `h : p ∈ ∅` | `absurd h Set.notMem_empty` |

**What "vacuous" is in Lean.** A hypothesis says something belongs to
`∅`. `Set.notMem_empty` says nothing does. `absurd h Set.notMem_empty`
proves any goal from the two. The same line closed Q65.

**The same pattern, also compiled:** `(∅ : Relation X X).domain = ∅`.

### Q68. Suppes' lemma: both terms of a pair of `A` are in `⋃⋃A` (9 December 2026)

**His words.** "Lemma: If an ordered pair <x,y> in A the x, y in UUA its
simple dom U rANGE".

**Why Suppes needs it.** With the Kuratowski pair, `⟨x, y⟩` is
`{{x}, {x, y}}`. If the pair is in `A`, then `{x, y}` is in `⋃A`, and `x`
and `y` are in `⋃⋃A`. That gives the book a set to separate the domain and
the range out of. (Claude's account of the usual reason; the page was not
read.)

**His reading is right for the typed relation.** There the set that holds
both terms is `R.domain ∪ R.range`, and the lemma is:

```lean
theorem mem_domain_union_range {X : Type u} {R : Relation X X} {x y : X}
    (h : (x, y) ∈ R) :
    x ∈ R.domain ∪ R.range ∧ y ∈ R.domain ∪ R.range
```

`R` has to be a `Relation X X`: the union needs both sets in one type.
Compiled in a scratch file (`SuppesField.lean`) and fully proved. Route:
`constructor`; `Set.mem_union_iff` turns each goal into an "or"; `left`
with `mem_domain_iff` and the witness `y`; `right` with `mem_range_iff`
and the witness `x`.

**Suppes' own form also fits the repo.** `Set.kuratowskiPair` exists in
`Constructions/KuratowskiPair/`:

```lean
theorem mem_sUnion_sUnion_of_kuratowskiPair_mem {X : Type u}
    {A : Set (Collection X)} {x y : X}
    (h : Set.kuratowskiPair x y ∈ A) :
    x ∈ ⋃₀ ⋃₀ A ∧ y ∈ ⋃₀ ⋃₀ A
```

It compiled with a proof, but rests on two of his open lemmas:
`mem_kuratowskiPair_iff` and `mem_pair_iff`. `mem_sUnion_iff` is proved.

**A name for `domain ∪ range`.** Textbooks call it the field of the
relation. The repo has no such definition.

### Q69. Suppes: a subset of a relation is a relation (9 December 2026)

**His words.** "Thm If R is relation, S subset R -> S relation".

**For a typed relation it is a type check.** `S ⊆ R` can only be written
when `S` and `R` are both of type `Relation X Y`, so `S` is a relation
before the hypothesis is read. Nothing to prove.

**With the predicate of Q65 it is a two-step proof.**

```lean
theorem IsRelation.subset {X : Type u} {Y : Type v} {P : Type w}
    [OrderedPairInterface X Y P] {R S : Set P}
    (hR : IsRelation X Y R) (hSR : S ⊆ R) : IsRelation X Y S
```

After `intro p hp` the state is `hp : p ∈ S` with the goal
`∃ x y, p = pair x y`. `hSR hp` moves `p` into `R`, and `hR p` gives the
pair. Compiled in a scratch file (`SuppesSubset.lean`), no hole.

**What the theorem turns into for typed relations.** "Being a relation"
passes to a subset; so does everything else that is stated pair by pair.
These have content, and all three compiled fully proved:

| Statement | Cites |
|---|---|
| `S ⊆ R → S.domain ⊆ R.domain` | `mem_domain_iff` |
| `S ⊆ R → S.range ⊆ R.range` | `mem_range_iff` |
| `R.SingleValued → S ⊆ R → S.SingleValued` | the definition |

The third is "a subset of a function is a function".

**A pattern in the first theorems.** Each of Suppes' "is a relation"
theorems is a type check here: the empty set (Q65), a subset (this one).
The typed counterpart with content is the same sentence about the domain,
the range or single-valuedness.

### Q70. Suppes: union, intersection and difference of relations (9 December 2026)

**His words.** "Thm, Important somewhat. If R and S are Relations R U S, R
inter S, and R ~ S are relations".

**Typed: three type checks.** `R ∪ S`, `R ∩ S` and `R \ S` are of type
`Relation X Y` when `R` and `S` are. Suppes' `R ~ S` is the repo's `R \ S`.

**Why it matters here anyway.** `Relation X Y` is `Set (X × Y)`, so every
theorem of the set algebra (`Theorems/Algebra.lean`, `Difference.lean`,
`Complement.lean`, ...) is already a theorem about relations, with nothing
restated. The relations between `X` and `Y` are a Boolean algebra for
free; Givant's chapter 1 starts from that.

**With the predicate of Q65.** Compiled in a scratch file
(`SuppesBoolean.lean`), no hole:

| Statement | Needs | Key step |
|---|---|---|
| `IsRelation (R ∪ S)` | both `R` and `S` are relations | `Set.mem_union_iff`, then `cases` on the "or" |
| `IsRelation (R ∩ S)` | only `R` | `Set.mem_inter_iff`, take `.1` |
| `IsRelation (R \ S)` | only `R` | `Set.mem_sdiff_iff`, take `.1` |

The last two are instances of Q69: `R ∩ S` and `R \ S` are subsets of `R`.
Only the union uses both hypotheses.

**Typed counterparts with content.** All compiled fully proved:

| Statement | Equality? |
|---|---|
| `(R ∪ S).domain = R.domain ∪ S.domain` | yes |
| `(R ∩ S).domain ⊆ R.domain ∩ S.domain` | no, inclusion only |
| `R.domain \ S.domain ⊆ (R \ S).domain` | no, inclusion only |

The intersection can be strict; compiled example: `R = {(0, 0)}`,
`S = {(0, 1)}` on the natural numbers. `0` is in both domains and
`R ∩ S` is empty. The same three hold for the range.

**The reason in one line.** The domain is defined with "there exists",
and "there exists" passes through "or" but not through "and".

### Q71. The field of a relation, and whether there is a better name (9 December 2026)

**His words.** "He deefines dom S and ran S to be the domain and range. He
defines the field of a relation to be dom S U ran S (is there a better
name)".

**Domain and range.** Already in the repo as `Relation.domain` and
`Relation.range`, with `mem_domain_iff` and `mem_range_iff`, both proved.

**"Field" is the standard name.** Enderton, *Elements of Set Theory*,
p. 40 (PDF 50), read today: "the domain of `R` (dom `R`), the range of `R`
(ran `R`), and the field of `R` (fld `R`)", with
`fld R = dom R ∪ ran R`. Suppes uses the same word, by his account.

**What else it could be called.**

| Name | Where it is used | Trouble |
|---|---|---|
| `field` | Suppes, Enderton; the word in "an ordering on its field" | the same word as the algebraic field |
| `support` | graph theory, for the vertices that have an edge | in analysis the support of a function is where it is not zero |
| `carrier`, `underlying set` | informal | the repo uses "carrier" for the set of a space |
| `fld` | Enderton's symbol | abbreviated; the readable-names rule wants the full word |

Mathlib has no name for it: its `SetRel` has `dom` and `cod` and nothing
for their union (read in the copy under `validation/mathlib`).

**Claude's opinion: keep `field`.** It is the word in both of his books,
it will be the word in every later statement about orderings, and it does
not collide in Lean: the relation's field is `Relation.field`, lowercase
and inside the namespace, written `R.field`; the algebraic one is the
class `Field`. A scratch file with both in one statement compiled
(`FieldName.lean`). The docstring should say it is not the algebraic
field.

**The definition, as compiled.**

```lean
def field {X : Type u} (R : Relation X X) : Set X :=
  R.domain ∪ R.range

theorem mem_field_iff {X : Type u} {R : Relation X X} {x : X} :
    x ∈ R.field ↔ (∃ y : X, (x, y) ∈ R) ∨ (∃ y : X, (y, x) ∈ R)
```

Only for `Relation X X`: the union needs one type. The lemma of Q68 is
then `(x, y) ∈ R → x ∈ R.field ∧ y ∈ R.field`.

**Also on Enderton p. 40.** His reason for the `⋃⋃A` lemma matches Q68:
"there exists a large set already containing all of the elements we
seek". And his identity relation on `ω` is `{⟨n, n⟩ | n ∈ ω}`.

### Q72. `mem_converse_iff`: `rw [Set.mem_setOf_iff]` does not find a set-builder (9 December 2026)

**His words.** "what did I do wrong?"

**The code**, in `Aim/Relations/Theorems/Relation.lean`:

```lean
theorem mem_converse_iff {X : Type u} {Y : Type v} {R : Relation X Y} {x : X} {y : Y} :
    (y, x) ∈ R.converse ↔ (x, y) ∈ R := by
  constructor
  . --
    intro hconv
    rw [Set.mem_setOf_iff] at hconv
```

**The message.**

```text
Tactic `rewrite` failed: Did not find an occurrence of the pattern
  @Membership.mem ?m.20 (Set ?m.20) Set.instMembership {y | ?m.22 y} ?m.21
in the target expression
  @Membership.mem (Y × X) (Relation Y X) Set.instMembership R.converse (y, x)
```

**The trouble.** `Set.mem_setOf_iff` rewrites `a ∈ {y | p y}`. The pattern
it looks for has a set-builder `{y | ...}` after the `∈`. The hypothesis is
`hconv : (y, x) ∈ R.converse`: after the `∈` stands the name `R.converse`,
and no set-builder is written there yet. `converse` is defined as a
set-builder, but `rw` does not open a definition to make a match. This is
the rule of Q31 again.

The message says "target expression" although the rewrite was `at hconv`.
It means the expression being rewritten, here the hypothesis.

**The answer.** Open the definition first, then rewrite. It is the step
already used in `mem_domain_iff` in the same file: `rw [domain] at hxDomain`.
Here the name to open is `converse`. Compiled in a scratch file on
9 December 2026, the hypothesis goes through these three forms:

```text
hconv : (y, x) ∈ R.converse                      -- as introduced
hconv : (y, x) ∈ {p | (p.snd, p.fst) ∈ R}        -- after opening `converse`
hconv : ((y, x).snd, (y, x).fst) ∈ R             -- after `Set.mem_setOf_iff`
```

The last line is the goal `(x, y) ∈ R` once `(y, x).snd` is computed to
`x` and `(y, x).fst` to `y`. Lean does that computation by itself when
checking an `exact`.

**How to read the message next time.** Look at what stands after the `∈`
in the second expression. If it is a name and the pattern wants `{y | ...}`,
the definition has not been opened.

**Status:** the cause is answered. He opened the definition with
`unfold converse at hconv` and closed the first bullet with the line
`apply?` gave (Q73). The second bullet is not started.

### Q73. The line `apply?` gave: `exact ((fun a ↦ hconv) ∘ fun a ↦ X) X` (9 December 2026)

**His words.** "I used apply? and it gave me this ... explain that exact
line".

**Where.** The first bullet of `mem_converse_iff`, after
`unfold converse at hconv` and `rw [Set.mem_setOf_iff] at hconv`. At that
point `hconv : ((y, x).snd, (y, x).fst) ∈ R` and the goal is `(x, y) ∈ R`.

**The short answer.** The line is `exact hconv` in a disguise. It uses
nothing but `hconv`.

**Reading it from the inside.**

| Piece | What it is |
|---|---|
| `fun a ↦ X` | a function that ignores its input `a` and returns `X` |
| `fun a ↦ hconv` | a function that ignores its input `a` and returns `hconv` |
| `f ∘ g` | composition: `(f ∘ g) t` is `f (g t)` |
| the last `X` | the input given to the composite |

So the term computes in two steps:

```text
((fun a ↦ hconv) ∘ fun a ↦ X) X
  = (fun a ↦ hconv) ((fun a ↦ X) X)      -- unfold ∘
  = (fun a ↦ hconv) X                    -- the inner function returns X
  = hconv                                -- the outer function returns hconv
```

Both functions throw their input away, so the `X`s are filler. Any term
would do in their place.

**Why `apply?` wrote it that way.** `apply?` tries the lemmas of the
library one after another and keeps one whose conclusion fits the goal.
`Function.comp` has the type `(β → δ) → (α → β) → α → δ`. Its conclusion
`δ` is any type at all, so it fits every goal. `apply?` then had three
holes to fill and filled them with what was in reach: `hconv` and `X`. The
suggestion is correct and tells nothing about the mathematics.

**Why it did not write `exact hconv`.** Claude's reading, not checked in
Lean's source: the search compares a hypothesis with the goal without
computing `(y, x).snd` to `x`, so it did not see that `hconv` already is
the goal. The full check that `exact` makes does compute it. `exact?` at
the same point gives the same odd line.

**Compiled in a scratch file, 9 December 2026.**

- The line `apply?` gave closes the goal.
- `exact hconv` in its place closes the goal.
- `((fun _ ↦ hconv) ∘ fun (_ : Type u) ↦ X) X = hconv` is proved by `rfl`.

**The rule to remember.** A line from `apply?` or `exact?` is a proof that
Lean accepts, not always the proof to keep. When it is made of
`fun a ↦ ...` pieces that ignore `a`, strip them and see what is left.

**Status:** answered. He kept `exact hconv`, and `mem_converse_iff` is
proved in both directions.

### Q74. `converse_converse`: two `have` lines that do not start the proof (9 December 2026)

**His words.** None: he pasted the code as it stood.

**The code**, in `Aim/Relations/Theorems/Relation.lean`:

```lean
theorem converse_converse {X : Type u} {Y : Type v} (R : Relation X Y) :
    R.converse.converse = R := by
  have hcc := R.converse.converse
  have heq := R.ext hcc
```

**The message**, reproduced in a scratch file:

```text
Application type mismatch: The argument
  hcc
has type
  Relation X Y
of sort `Type (max u v)` but is expected to have type
  ∀ (x : X × Y), x ∈ R ↔ x ∈ ?m.16
of sort `Prop` in the application
  Set.ext hcc
```

**Trouble 1: `hcc` is a relation, not a fact.** `have h := t` gives the
name `h` to the term `t`. Here `t` is `R.converse.converse`, which is a
relation. So `hcc` is a relation. It is not the statement that anything
is equal to anything. And `have` forgets what the term was: the context
after that line reads `R hcc : Relation X Y`, two relations with nothing
said to join them.

**Trouble 2: `Set.ext` is given a relation where it takes a proof.**
`R.ext` is `Set.ext`, because a relation is a set. Its type is

```text
Set.ext : (∀ x, x ∈ S ↔ x ∈ T) → S = T
```

It takes a proof that `S` and `T` have the same members and returns
`S = T`. The line hands it `hcc`, a relation. That is what the message
says: the argument has the type `Relation X Y` and a proof of
`∀ x, x ∈ R ↔ x ∈ ...` was expected.

**The way in.** The goal is an equality of two sets, so `Set.ext` is used
on the goal, backwards, as in `union_comm`
(`Aim/SetTheory/Theorems/Algebra.lean`, line 17): `apply Set.ext`, then
`intro`. Compiled in a scratch file, the goal goes through these forms:

```text
⊢ R.converse.converse = R                                  -- at the start
⊢ ∀ (x : X × Y), x ∈ R.converse.converse ↔ x ∈ R            -- after apply Set.ext
p : X × Y
⊢ p ∈ R.converse.converse ↔ p ∈ R                          -- after intro p
```

**What is new here.** The member `p` is a pair that is not written out.
`mem_converse_iff` is stated for a pair written `(y, x)`, so it does not
fit `p` as it stands. A pair can be split into its two entries with
`obtain`, shown here on a different statement:

```lean
example {X : Type u} {Y : Type v} (p : X × Y) : p = (p.1, p.2) := by
  obtain ⟨a, b⟩ := p
  -- ⊢ (a, b) = ((a, b).fst, (a, b).snd)
  rfl
```

After the `obtain`, every `p` in the goal is written `(a, b)`.

**Status:** the two troubles are answered and the way in is given. The
proof is his to write. A proof along this way compiled in a scratch file
on 9 December 2026, so the statement is provable as it stands.

### Q75. `converse_converse` by two inclusions (9 December 2026)

**His words.** "Can I do R subset hcc and hcc subset R?"

**The short answer.** Yes, with `R.converse.converse` written out in place
of `hcc`.

**The theorem that joins two inclusions.** He proved it himself, in
`Aim/SetTheory/Theorems/Subset.lean`:

```text
Set.subset_antisymm : S ⊆ T → T ⊆ S → S = T
```

**Why not `hcc`.** After `have hcc := R.converse.converse`, Lean keeps the
name and its type and forgets the term (Q74). The goal `R ⊆ hcc` then
reads, in the scratch file:

```text
R hcc : Relation X Y
⊢ R ⊆ hcc
```

That asks for `R` to be a subset of a relation about which nothing is
known. It is not provable. Write `R.converse.converse` where `hcc` stood.

**Two ways to set it out**, both compiled on 9 December 2026.

On the goal, with `apply`. Two goals appear, in this order:

```text
apply Set.subset_antisymm

case hST
⊢ R.converse.converse ⊆ R

case hTS
⊢ R ⊆ R.converse.converse
```

Or as two facts with their statements written, then joined:

```lean
have h1 : R.converse.converse ⊆ R := by
  sorry
have h2 : R ⊆ R.converse.converse := by
  sorry
exact Set.subset_antisymm h1 h2
```

The difference from Q74's first line: here each `have` has a statement
after the colon, so the name stands for a fact, with a proof to give.

**Each inclusion.** It opens the way his other inclusions do:
`rw [Set.subset_def]`, then `intro` an element and the fact that it is a
member. The element is again a pair that is not written out, so the
`obtain` of Q74 is needed in each half.

**Compared with `Set.ext`.** The two inclusions are the two directions of
the one "if and only if" that `apply Set.ext` leaves. Both ways are
correct. With `Set.ext` the pair is split once; with two inclusions it is
split twice.

**Status:** answered. A proof by two inclusions compiled in a scratch
file. Which way he takes is his choice.

### Q76. `exact Set.subset_antisymm (fun ⦃x⦄ a ↦ a) fun ⦃x⦄ a ↦ a` (9 December 2026)

**His words.** "Explain this line".

**Where.** A one-line proof of `converse_converse`, of the kind `exact?`
gives.

**Its three parts.**

| Part | What it is |
|---|---|
| `Set.subset_antisymm` | `S ⊆ T → T ⊆ S → S = T`; it takes two proofs |
| `(fun ⦃x⦄ a ↦ a)` | the first proof: `R.converse.converse ⊆ R` |
| `fun ⦃x⦄ a ↦ a` | the second proof: `R ⊆ R.converse.converse` |

The second `fun` has no parentheses because it is the last argument.

**Why a function is a proof of an inclusion.** `S ⊆ T` is defined in
`Aim/SetTheory/Set.lean` as `∀ ⦃x⦄, x ∈ S → x ∈ T`. A proof of that is a
function: given an element `x` and a proof `a` that `x ∈ S`, it returns a
proof that `x ∈ T`. The braces `⦃x⦄` are the ones in the definition; they
say that `x` is filled in by Lean.

**Why the function can return `a` unchanged.** `fun ⦃x⦄ a ↦ a` hands back
the proof it was given. So `a`, a proof of `x ∈ R.converse.converse`, is
accepted as a proof of `x ∈ R`. Lean accepts it because the two statements
are the same once `converse` is opened twice:

```text
p ∈ R.converse.converse
  is  (p.2, p.1) ∈ R.converse                -- open the outer converse
  is  ((p.2, p.1).2, (p.2, p.1).1) ∈ R       -- open the inner converse
  is  (p.1, p.2) ∈ R                         -- compute .2 and .1
  is  p ∈ R                                  -- a pair is its two entries
```

Lean does all four steps by computation when it checks the `exact`.

**Compiled in a scratch file, 9 December 2026.**

- The line as given proves the theorem.
- `(p ∈ R.converse.converse) = (p ∈ R)` is proved by `rfl`.
- The whole theorem, `R.converse.converse = R`, is proved by `rfl`.
- The same function does not prove `S ∩ T ⊆ T ∩ S`:
  "`a` has type `x ∈ S ∩ T` but is expected to have type `x ∈ T ∩ S`". So
  `fun a ↦ a` works only when the two sides compute to the same thing.

**Is it the proof to keep?** Claude's opinion: no. It is correct, and it
shows that the theorem is true by computation alone. But it does not use
`mem_converse_iff`, and it does not say why the theorem holds. The project
rule in `AGENTS.md` is that proofs cite the membership lemmas and only
`TypedSet.lean` relies on what a set is underneath; this line gets its
result by having Lean open the definitions. The conventions check does not
catch it. The proof through `Set.ext` or two inclusions, the pair split,
and `mem_converse_iff` is the one that follows the rule.

**The rule to remember.** When `exact?` answers with identity functions,
the two sides are the same by computation. That is worth knowing about the
definitions. It is not a reason to skip the proof by the membership lemma.

**Status:** answered. He kept the proof through `Set.ext` (Q77).

### Q77. `converse_converse`, his proof (9 December 2026)

**His words.** "How about this one?"

**The code**, as it stands in `Aim/Relations/Theorems/Relation.lean`:

```lean
theorem converse_converse {X : Type u} {Y : Type v} (R : Relation X Y) :
    R.converse.converse = R := by
  apply Set.ext
  intro ⟨x, y⟩
  rw [mem_converse_iff]
  rw [mem_converse_iff]
```

**The answer.** It is correct and it is the proof to keep.
`lake build Aim.Relations.Theorems.Relation` succeeds with no `sorry` in
the file, and the conventions check passes.

**What each line does.**

```text
⊢ R.converse.converse = R                                -- at the start
⊢ ∀ (x : X × Y), x ∈ R.converse.converse ↔ x ∈ R          -- apply Set.ext
⊢ (x, y) ∈ R.converse.converse ↔ (x, y) ∈ R              -- intro ⟨x, y⟩
⊢ (y, x) ∈ R.converse ↔ (x, y) ∈ R                       -- rw [mem_converse_iff]
⊢ (x, y) ∈ R ↔ (x, y) ∈ R                                -- rw [mem_converse_iff]
```

**Two things he did that were not in the hints.**

- `intro ⟨x, y⟩` introduces the pair and splits it in one step. It is
  `intro p` followed by `obtain ⟨x, y⟩ := p`.
- There is no closing line. After a rewrite, `rw` tries `rfl`. The last
  goal has the same statement on both sides of `↔`, so `rfl` closes it.

**Why this one and not the line of Q76.** Each step names its reason: two
sets are equal when they have the same members, and `mem_converse_iff` is
used once for each converse. It cites the membership lemma, as the project
rule asks.

**Status:** proved. With `mem_converse_iff` (Q72, Q73) both converse stubs
are done.

### Q81. Record the dependency: `⋃⋃A` before domain and range (9 December 2026)

*Written as Q72 on 9 December, before the reset of 10 December; renumbered
when the commit that holds it was merged back.*

**His words.** "Do we record this: Enderton: his reason for the ⋃⋃A lemma
... it's a total dependency/requirement".

**Yes, and it is recorded in two places.** Read on the page first:
Enderton, Lemma 3D, p. 41 (PDF 51): "If `⟨x, y⟩ ∈ A`, then `x` and `y`
belong to `⋃⋃A`", and after it "This lemma indicates how we can use subset
axioms to construct the domain and range of `R`", with
`dom R = {x ∈ ⋃⋃R | ∃ y, ⟨x, y⟩ ∈ R}` and the same for `ran R`.

- `Aim/Relations/READINGS.MD`, under Enderton, "Relations": the
  dependency with its pages, and exercises 6 to 8 of p. 41.
- `TODO.md`, SET-002 (the ZFC construction): the forced order, so the
  axiomatic development meets it when it starts.

**The chain.** Pairing and the Kuratowski pair; the union axiom twice;
Lemma 3D; a subset axiom; then `dom`, `ran`, `fld`.

**Why the typed files do not show it.** `Relation.domain` is a set-builder
on the type `X`, and the type plays the part of the large set. The
requirement is real; the type discharges it without a lemma.
