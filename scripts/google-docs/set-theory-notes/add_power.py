# -*- coding: utf-8 -*-
"""The part "The Power Set Axiom" of "Set Theory Notes".
Every Lean line is in Power.lean beside this file.
Run:  python add_power.py <index of the document's final newline>
      (the last paragraph of the document must be empty)
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

b.h(1, "The Power Set Axiom")
b.p("The fifth axiom is the power set. Given a set A, it says two things at once: the power set of A "
    "exists, and its members are exactly the subsets of A. So before the axiom can be written, "
    "“subset” needs a meaning and a symbol.")

b.h(2, "Subsets")
b.p("**Definition.** Let A and B be sets. A is a subset of B, written A ⊆ B, when every member of A "
    "is a member of B (Enderton, p. 3).")
b.p("This is a definition and not an axiom. It introduces no new set. It is a shorter way of saying "
    "something about membership.")
b.p("In Lean the symbol `⊆` belongs to a type class that Lean already has, `HasSubset`. As with `∈` "
    "and `∅`, we supply an instance. It tells Lean what `⊆` means when both sides are of type "
    "`ZFCSet`.")
b.code("""
instance : HasSubset ZFCSet where
  Subset lhs rhs := ∀ s : ZFCSet, s ∈ lhs → s ∈ rhs
""")
b.p("Read: for sets `lhs` and `rhs`, the left-hand and right-hand sides, `lhs ⊆ rhs` means that "
    "every set s that belongs to `lhs` belongs to `rhs`. The class has one field, `Subset`, and the "
    "instance fills it in. Without this instance Lean stops at the first `⊆` with “failed to "
    "synthesize instance of type class `HasSubset ZFCSet`”.")
b.p("**Member and subset are different questions.** To decide whether A ∈ B, look at A as one "
    "object and see whether it is among the members of B. To decide whether A ⊆ B, open A and see "
    "whether each of its members is among the members of B (Enderton, p. 4). The empty set shows the "
    "difference: ∅ ⊆ ∅, but ∅ ∉ ∅.")
b.p("**Two things are called “subset”.** One is the relation ⊆ just defined. The other is the "
    "sixth axiom in our list, the subset axioms, also called separation (Enderton, p. 21). They are "
    "named so because the set they give is a subset of the set it was cut from. The power set axiom "
    "needs only the relation, so the order of the axioms stays as it is.")

b.h(2, "The power set")
b.p("Gather all the subsets of A into one set. That set is the power set of A, written 𝒫A. Three "
    "examples from Enderton (p. 4):")
b.code("""
𝒫∅ = {∅}
𝒫{∅} = {∅, {∅}}
𝒫{0, 1} = {∅, {0}, {1}, {0, 1}}
""")
b.p("A set with n members has 2ⁿ subsets, so the power set grows fast.")
b.p("**The power set is never empty.** For every set A, ∅ ⊆ A and A ⊆ A, so ∅ and A are both "
    "members of 𝒫A. The first example is the extreme case. The empty set has no members, and still "
    "it has one subset, itself. So 𝒫∅ = {∅}, a set with one member, and 𝒫∅ is not ∅.")
b.p("This tells us what is in a power set once we have one. It does not tell us that there is one. "
    "That is the work of the axiom.")

b.h(2, "The axiom of the power set")
b.p("For every set, there is a set whose members are exactly its subsets.")
b.box("Axiom", "5 — Power Set",
      "Let A be a set. Then there exists a set B such that, for every set x, x ∈ B if and only if "
      "x ⊆ A.\n"
      "∀A ∃B ∀x (x ∈ B ↔ x ⊆ A)")
b.p("(Enderton, p. 18.) As with pairing, “exactly” is an “if and only if”: every subset of A is a "
    "member of B, and B has no other members. With the definition of ⊆ written out, the condition "
    "x ⊆ A is ∀t (t ∈ x → t ∈ A).")
b.p("In Lean:")
b.code("""
axiom Powerset :
    ∀ A : ZFCSet, ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A
""")
b.p("Read: for every set A there exists a set ℬ such that every set x is a member of ℬ exactly when "
    "x ⊆ A. In the file the axiom is on one line. It is broken in two here to fit the page.")
b.note("Styled letters",
       "`ℬ` is a script B, typed `\\McB`. Lean accepts script, fraktur and double-struck letters in "
       "names. It does not accept the italic ones (`\\MiB`), which may appear only in comments and "
       "in the text of a notation. The script P, `\\McP`, is kept free for the power set itself.")
b.p("The axiom has the form of the pairing axiom: “there exists”. The file does not go on to give "
    "the set a name. Enderton does, on p. 19: 𝒫A is the set whose members are exactly the subsets "
    "of A, and extensionality makes it the only one. In Lean that step would be the one taken for "
    "the pair, with `Classical.choose`. The two examples below do not need it.")

b.h(2, "First example: the power set exists")
b.code("""
example (A : ZFCSet) :
    ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A := by
  exact Powerset A
""")
b.p("In English: let A be a set. Then there exists a set ℬ whose members are exactly the subsets of "
    "A. The proof applies the axiom to A.")

b.h(2, "Second example: the power set of a pair")
b.code("""
example (one two : ZFCSet) :
    ∃ P : ZFCSet,
      (∀ x : ZFCSet, x ∈ P ↔ x ⊆ {one, two}) ∧
      EmptySet ∈ P ∧
      {one, one} ∈ P ∧
      {two, two} ∈ P ∧
      {one, two} ∈ P := by
  obtain ⟨P, hP⟩ := Powerset {one, two}
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hP]
    intro x hx
  · exact False.elim (emptySetNoMembers x hx)
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inl hx
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inr hx
  · exact hx
""")
b.p("In English: let one and two be sets. Then there exists a set P such that")
b.p("1. for every set x, x ∈ P if and only if x ⊆ {one, two};")
b.p("2. ∅ ∈ P;")
b.p("3. {one} ∈ P;")
b.p("4. {two} ∈ P;")
b.p("5. {one, two} ∈ P.")
b.p("This is Enderton's third example, 𝒫{0, 1}, with the four subsets named. `one` and `two` are "
    "names of two sets, not numbers. `{one, one}` is the singleton {one}: Enderton defines {x} as "
    "{x, x} (p. 19). Nothing says that the two sets differ. If they are equal the four subsets are "
    "not all different, and the statement is still true.")
b.p("The proof has three stages.")
b.p("**Get the set.** `obtain ⟨P, hP⟩ := Powerset {one, two}` applies the axiom to the pair and "
    "opens the result. P is the set, and `hP` is its property: x ∈ P if and only if x ⊆ {one, two}.")
b.note("Opening a proof of existence",
       "A proof of “there exists a P such that …” holds two things, a P and a proof about it. "
       "`obtain ⟨P, hP⟩ := …` takes them out and names them. This is allowed here because we are "
       "proving a statement. In the pairing part it was not allowed, because there we were writing "
       "a definition, and that is why `Classical.choose` was needed.")
b.p("**Split the goal.** `refine ⟨P, hP, ?_, ?_, ?_, ?_⟩` answers “there exists” with P, proves "
    "the first conclusion with `hP`, and leaves the other four as goals.")
b.note("Goals left for later",
       "`⟨…⟩` builds a proof from its parts: of “there exists” from a witness and a proof, of an "
       "“and” from two proofs. `refine` accepts `?_` in place of a part and turns each `?_` into a "
       "goal still to be proved. `all_goals` runs the tactics beneath it on every open goal. Each "
       "`·` after that takes the next goal alone.")
b.p("**Prove the four memberships.** Each goal says that some set belongs to P. `rw [hP]` rewrites "
    "it into “that set ⊆ {one, two}”. `intro x hx` then takes a set x and the hypothesis `hx` that "
    "x belongs to the smaller set, and the goal becomes x ∈ {one, two}. The four cases:")
b.p("1. ∅: `hx` says x ∈ ∅, which the empty set axiom forbids, so the case cannot arise.")
b.p("2. {one}: `simp only [mem_pair, or_self]` turns `hx` into x = one and the goal into x = one ∨ "
    "x = two. `Or.inl hx` proves the left side.")
b.p("3. {two}: the same, with `Or.inr hx` for the right side.")
b.p("4. {one, two}: `hx` is the goal.")
b.note("simp only",
       "`simp only [a, b]` rewrites with the listed rules and no others. `at hx ⊢` applies it to "
       "the hypothesis `hx` and to the goal. Here `mem_pair` replaces membership in a pair by an "
       "“or”, and `or_self` replaces “p or p” by p.")

b.h(2, "The file so far")
b.p("These lines follow the example about the union.")
b.code("""
instance : HasSubset ZFCSet where
  Subset lhs rhs := ∀ s : ZFCSet, s ∈ lhs → s ∈ rhs

axiom Powerset :
    ∀ A : ZFCSet, ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A

example (A : ZFCSet) :
    ∃ ℬ : ZFCSet, ∀ x : ZFCSet, x ∈ ℬ ↔ x ⊆ A := by
  exact Powerset A

example (one two : ZFCSet) :
    ∃ P : ZFCSet,
      (∀ x : ZFCSet, x ∈ P ↔ x ⊆ {one, two}) ∧
      EmptySet ∈ P ∧
      {one, one} ∈ P ∧
      {two, two} ∈ P ∧
      {one, two} ∈ P := by
  obtain ⟨P, hP⟩ := Powerset {one, two}
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hP]
    intro x hx
  · exact False.elim (emptySetNoMembers x hx)
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inl hx
  · simp only [mem_pair, or_self] at hx ⊢
    exact Or.inr hx
  · exact hx
""")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)
n = 44
for i in range(0, len(sty), n):
    io.open(os.path.join(OUT, "style-%d.json" % (i // n + 1)), "w", encoding="utf-8").write(dump(sty[i:i + n]))
print("style files", (len(sty) + n - 1) // n)

# every code line shown must be in Power.lean (indentation aside); the three paper lines are exempt
src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in io.open(os.path.join(here, "Power.lean"), encoding="utf-8").read().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S) + re.findall(r'b\.code\("([^"\n]+)"\)', src)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean and not l.startswith("𝒫")]
print("code lines not in Power.lean:", missing)
