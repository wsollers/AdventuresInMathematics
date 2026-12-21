# Set interface: prompt

Written on 21 December 2026, at the user's request: "Write a prompt that
explains what I want to do." It describes the repository at commit
`e05bb2a`. Backlog items: SET-008 and SET-003 in the root `TODO.md`.

**How to use it.** Open a new Claude Code session on
`F:\repos\AdventuresInMathematics` and paste everything below the line.
Add one sentence of your own first: what you decided since, and what you
want done first.

Words in quotation marks are the user's. Anything marked "finding" is
Claude's and was not confirmed by him.

---

I am redesigning the set layer of this repository. Before you answer
anything, bring yourself up to date; this prompt may be out of date, and
the files are the truth where they differ from it.

## What I want

This repository formalizes undergraduate mathematics in Lean 4 from first
principles, without Mathlib. The set layer is `Aim/SetTheory/`. It has a
contract, the class `SetInterface`, and constructions that certify
against it. The typed set (`Set X := X → Prop`) is the one every other
subject uses.

The problem: nothing uses the certificates. Every set theorem is proved
about the concrete typed set, so the proof that the typed set satisfies
`SetInterface` is a proof nothing depends on. "We are using a concrete
set instead of a set interface. It makes the whole proving satisfaction
worthless. We should fix that."

What I want instead:

1. **Outward: `Set`.** "The outward facing interface will be called Set."
   It is "identical to what we have": the same type, operations, notation
   and lemma names that other subjects use today. It should be "a drop in
   replacement for leans typed set", checked "most likely in the
   validation code not the main code" (`validation/mathlib`, SET-003).
2. **Inward: `SetInterface`.** "Inwardly we will have SetInterface with
   the minimum Sets have to provide to be able to prove the theorems Set
   uses."
3. **Constructions certify against `SetInterface`.** The typed set and
   ZFC now; NBG and TG later. TG will have an axiom of universes.
4. **Contents of the interface.** "It should have the index, collection,
   families, class as well as the algebraic laws."
5. **A switch.** "A switch that defaults Set to the TypeSet impl, then
   changeable in a section."

## Decided

- **A type `X` of the contract corresponds to one ZFC set `A`,** not to
  the type of all ZFC sets. The elements are the members of `A`, the sets
  are the subsets of `A`, `univ` is `A`, `Sᶜ` is `A \ S`, and
  comprehension is Separation inside `A`. So ZFC provides `univ` and `ᶜ`,
  and it certifies once for each set `A`, as the typed set does once for
  each type `X`.
- **A construction also owes a power space and a product space.**
  `SetInterface X S` covers what speaks of one space. Collections, `⋃₀`,
  `⋂₀`, `𝒫` and covers speak of sets of sets; a product speaks of sets of
  pairs.

## Findings, not confirmed by me

- The three fields of `SetInterface` (comprehension, its law,
  extensionality) are already the minimum while `Set` keeps `univ` and
  `ᶜ`.
- `Set X` has to stay the concrete typed set. A ZFC space is a set, not a
  type, so ZFC cannot stand behind the name `Set X`. What ZFC gains is
  the theorems, through proofs written once over `SetInterface`.
- The switch works as section variables:
  `variable {X} {S} [Membership X S] [SetInterface X S]`. A theorem
  written there applies to typed sets by default and to ZFC subsets in a
  ZFC section; Lean chooses by the type of the sets. A switch on the name
  `Set` does not work: a theorem is checked once, where it is declared.
- Proposed form of the power-space and product-space obligation: no new
  laws. The construction certifies `SetInterface` again with its sets as
  elements, and supplies `OrderedPairInterface` with `SetInterface` on
  the pairs. Notation then needs a small class with no laws that points
  from a set type to its collection type.
- My list in point 4 leaves out parts of the present surface: the
  operations themselves, the 16 membership lemmas, the subset laws,
  `Nonempty` and `Disjoint`, power set, pair, product, finite sets,
  covers.
- The proofs in `Theorems/Membership.lean` open the representation of a
  set (`whnf`, and `exact` across a definitional unfolding). They do not
  cite the comprehension law. They are the proofs that change if the
  theorems are restated.
- Class: over one space every class is a set, so `Class X` and `Set X`
  agree in every certified model. They differ only for the type of all
  ZFC sets, which is outside the contract.

## Decisions that are mine and still open

1. The form of the power-space and product-space obligation: accept the
   proposed one, or a new class.
2. Whether the set theorems are restated over `SetInterface`, and
   whether one file (`Theorems/Algebra.lean`, 20 theorems, none open) is
   tried first in a scratch copy.
3. If they are restated: whether each outward theorem `Set.name` becomes
   a one-line citation of the generic theorem, or stays as a second
   proof.
4. Which of the parts left out of my list belong in the interface, and
   what "class" means there.
5. What "drop in" means: the same sets and operations, or also Mathlib's
   lemma names (7 of our 16 membership lemma names match Mathlib's).
6. Who writes the ZFC certificate into
   `Constructions/ZFCSet/Satisfies/SetInterface.lean`. Its module comment
   still says the question is not settled.
7. The ZFC product certificate. It needs the ordered pair theorem for
   the Kuratowski pair in ZFC (Enderton, Theorem 3A), which `ZFCSet.lean`
   does not have.
8. Whether TG is built on `ZFCSet` or states its axioms on its own type.
9. Whether I re-prove the membership lemmas from `mem_setOf_iff`.

## Read first, in this order

1. `AGENTS.md` at the root, then the entries SET-008 and SET-003 in
   `TODO.md`.
2. `architecture/set-interfaces.md`, in particular "ZFC, NBG and TG
   (later)".
3. The working notes `Aim/Topology/Topology/NOTES.md`, entries Q580 to
   Q601. Search for `### Q580`; do not read the whole file.
4. `Aim/SetTheory/SetInterface.lean`, `Set.lean`,
   `Theorems/Membership.lean`, `Constructions/TypedSet/TypedSet.lean` and
   its `Satisfies/SetInterface.lean`, `Constructions/ZFCSet/ZFCSet.lean`
   and its `Satisfies/SetInterface.lean`.
5. The scratch files in `tmp/`. They hold the only compiled evidence for
   the findings above. `tmp/` is ignored by git, so they exist on this
   machine only. Compile one with `lake env lean tmp/<name>.lean`.

   | File | What it shows |
   |---|---|
   | `SetGeneric.lean` | one model up to isomorphism; a generic union |
   | `SetLayers.lean` | the weaker contract; ZFC over a set meets `SetInterface` |
   | `SetPower.lean` | power space and product space, typed set and ZFC |
   | `SetPowerFind.lean` | Lean cannot find the collection type; the pointer class |
   | `SetSwitch.lean` | the switch as section variables; the name switch failing |
   | `MemUnionCheck.lean` | `mem_union_iff` with the representation sealed |
   | `ClassBridge.lean` | classes of ZFC sets meet `SetInterface` |
   | `ZFCStructure.lean` | `ZFCSet` as the universe of a first-order structure |
6. Run `git log --oneline e05bb2a..HEAD -- Aim/SetTheory architecture TODO.md`
   to see what changed since this was written, and
   `lake build Aim.SetTheory.SetTheoryAggregator`.
7. Your memory notes, if this machine has them:
   `coach-role-user-writes`, `never-solve-unless-asked`,
   `notes-record-his-troubles`, `commit-on-main-shared-checkout`,
   `other-ai-output-is-opinion`, `duplication-for-learning`.

Then tell me in a few lines where we stand and what you found changed,
and ask which open decision I want to take first. Do not start anything
on your own.

## Rules

- I write the Lean under `Aim/`. Do not write declarations or proofs
  there unless I ask in words. A `sorry` of mine stays a `sorry`.
- Try things in `tmp/`. Say what compiled and what did not, with Lean's
  message. A claim that something compiles needs a build.
- No Mathlib in the core. Comparison with Mathlib lives in
  `validation/mathlib` only, and there you write the proofs.
- Other subjects import the interface files under `Aim/SetTheory/`,
  never `Constructions/`. Only `TypedSet.lean` may use the fact that a
  set is a predicate.
- A set is an uppercase letter, an element a lowercase letter.
- Record every question I ask, with my words quoted, in
  `Aim/Topology/Topology/NOTES.md` after the last `### Q` number, in the
  same turn as the answer.
- A finding of yours is not a decision of mine. Record a decision only
  when I state it. Output I paste from another AI gets your opinion and
  decides nothing.
- Commit on `main`, never switch branches, commit and push without being
  asked. Stage only files you changed; leave my uncommitted edits alone.
- Run `python scripts/check_conventions.py` before finishing any change
  to the Lean sources.
