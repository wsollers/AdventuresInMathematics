# -*- coding: utf-8 -*-
"""The part "The First Axioms: Extensionality and the Empty Set" of
"Set Theory Notes". Every Lean line is in FirstAxioms.lean beside this file.
Run:  python add_first_axioms.py <index of the document's final newline>
      (the last paragraph of the document must be empty)
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

b.h(1, "The First Axioms: Extensionality and the Empty Set")
b.p("We now have a type of sets, placed in a Lean universe, and a membership relation on it. Both are "
    "primitive: nothing has been said yet about how they behave. The axioms of ZFC say it. They are "
    "the starting points of the theory. Every theorem of axiomatic set theory is proved from them, and "
    "they themselves are not proved. Enderton states ten axioms. This part takes the first two.")

b.h(2, "The axiom of extensionality")
b.p("A set is determined by its members. Two sets with the same members are the same set, however "
    "differently the two were described.")
b.box("Axiom", "1 — Extensionality",
      "Let A and B be sets. Suppose that for every set x, x ∈ A if and only if x ∈ B. Then A = B.\n"
      "∀A ∀B [ ∀x (x ∈ A ↔ x ∈ B) → A = B ]")
b.p("(Enderton, p. 17.) The hypothesis is the exact form of “the same members”. It speaks of an "
    "arbitrary set x: whichever x is chosen, if it is a member of one of the two sets, then it is a "
    "member of the other. So no member of A is missing from B, and no member of B is missing from A.")
b.p("**The converse.** The axiom gives one direction only. The other direction, that equal sets have "
    "the same members, needs no axiom. If A = B, then A and B are one object, so whatever is true of "
    "A is true of B (Enderton, p. 2). The two directions together give the familiar form: two sets are "
    "equal if and only if they have the same members.")
b.p("In Lean the axiom is one declaration.")
b.code("""
axiom Extensionality (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B
""")
b.p("Read it piece by piece. `(A B : ZFCSet)` is “let A and B be sets”. `∀ x : ZFCSet,` is “for every "
    "set x”. `↔` is “if and only if”, and the arrow before `A = B` is “then”. The axioms are written "
    "after `end ZFCSet`, directly in `Aim`, so the full name of this one is `Aim.Extensionality`.")

b.h(2, "Using the axiom")
b.p("An example shows how the axiom is used.")
b.code("""
example (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B := by
  intro h
  exact Extensionality A B h
""")
b.note("Applying a statement",
       "A statement that has been assumed or proved is used like a function. `Extensionality A B` is "
       "the axiom for the particular sets `A` and `B`. It is an implication, so it still waits for a "
       "proof of its hypothesis. Given such a proof `h`, the term `Extensionality A B h` is a proof of "
       "the conclusion `A = B`.")
b.p("Read: `intro h` assumes that A and B have the same members and calls that assumption `h`. Then "
    "`exact Extensionality A B h` hands the two sets and `h` to the axiom, which returns `A = B`. "
    "Later proofs use extensionality in just this way: to prove that two sets are equal, prove that "
    "they have the same members.")

b.h(2, "The axiom of the empty set")
b.p("The empty set is the set that has no members. The second axiom says that there is such a set.")
b.box("Axiom", "2 — Empty Set",
      "There exists a set B such that, for every set x, x ∉ B.\n"
      "∃B ∀x (x ∉ B)")
b.p("(Enderton, p. 18.) Enderton then gives this set the name ∅. He points out that a name needs two "
    "facts: that at least one set has no members, and that at most one does. The axiom supplies the "
    "first fact. Extensionality supplies the second.")
b.p("**Is the axiom needed?** In the end it is not. Enderton remarks that some of the axioms on his "
    "list are redundant (p. 18), without saying there which ones. The empty set axiom is one. Once the "
    "subset axioms are available and some set c is known to exist, the members x of c with x ≠ x form "
    "a set, and that set has no members. We state the axiom separately all the same, because it gives "
    "us ∅ at once and keeps the first steps simple.")

b.h(2, "The empty set in Lean")
b.p("We follow the pattern used for membership: axioms declare the mathematics, and then a class "
    "connects it to Lean's notation. Enderton's axiom says “there exists”. In Lean we declare the "
    "set itself, by name, and then state in a second axiom that it has no members.")
b.code("""
axiom EmptySet : ZFCSet

axiom emptySetNoMembers (x : ZFCSet) : ¬ x ∈ EmptySet
""")
b.p("Read: there is a set `EmptySet`, and for every set x, x is not a member of `EmptySet`. Together "
    "the two declarations give what Enderton's axiom gives, a set without members, and they name it. "
    "They do not say that `EmptySet` is the only set without members. That is a theorem, and its "
    "proof uses extensionality.")

b.h(2, "The symbol ∅")
b.p("Lean has the symbol `∅` built in. It belongs to a class, `EmptyCollection`, which lists one "
    "thing, `emptyCollection`. An instance tells Lean which set that is, in the way the instance of "
    "`Membership` gave a meaning to `∈` (see the Lean note on type classes).")
b.code("""
noncomputable instance : EmptyCollection ZFCSet where
  emptyCollection := EmptySet
""")
b.note("Noncomputable",
       "Lean normally compiles each definition into a program that can be run. `EmptySet` comes from "
       "an axiom, so there is nothing to run, and Lean reports an error when a definition needs its "
       "value. The word `noncomputable` tells Lean not to compile the definition. It changes nothing "
       "about what can be proved. The instance of `Membership` did not need the word, because its "
       "value is a statement, and statements are never compiled.")
b.p("From here on `∅` means `EmptySet` wherever Lean expects a set. Where Lean cannot tell which type "
    "is meant, write `(∅ : ZFCSet)`.")

b.h(2, "Two examples")
b.p("The first example says that the empty set has no members. It restates the axiom, and its proof "
    "shows how a negation is handled.")
b.code("""
example (A : ZFCSet) : A ∉ EmptySet := by
  intro h
  have hcontra := emptySetNoMembers A
  contradiction
""")
b.note("Negation",
       "`¬ P` is defined as `P → False`, and `x ∉ A` is short for `¬ x ∈ A`. So a negation is proved "
       "like an implication: `intro h` assumes `P`, and the goal becomes `False`. In the other "
       "direction, `False.elim` turns a proof of `False` into a proof of any statement at all. The "
       "tactic `contradiction` closes a goal when the hypotheses contain a statement together with "
       "its negation.")
b.p("In English: let A be a set. Then A ∉ ∅.")
b.p("~~Proof.~~ Suppose A ∈ ∅. By the axiom of the empty set, A ∉ ∅. The two contradict each other. □")
b.p("In the Lean proof, `intro h` makes the supposition, the line beginning `have` brings in the "
    "axiom for this A under the name `hcontra`, and `contradiction` finishes.")
b.p("The second example says that the empty set is a subset of every set. A set A is a subset of a "
    "set B when every member of A is also a member of B (Enderton, p. 3). The file has no symbol `⊆` "
    "yet, so the example writes the condition out.")
b.code("""
example (A : ZFCSet) : ∀ x : ZFCSet, x ∈ EmptySet → x ∈ A := by
  intro x hx
  exact False.elim (emptySetNoMembers x hx)
""")
b.p("In English: let A be a set. Then every member of ∅ is a member of A.")
b.p("~~Proof.~~ Let x be a member of ∅. By the axiom of the empty set there is no such x, so there is "
    "nothing to check. □")
b.p("A statement that holds because there is nothing to check is called vacuously true (Enderton, "
    "p. 3). In the Lean proof, `intro x hx` takes a set x and the supposition `hx : x ∈ EmptySet`. The "
    "term `emptySetNoMembers x` is a proof of `¬ x ∈ EmptySet`. Applied to `hx` it gives a proof of "
    "`False`, and `False.elim` turns that into the goal `x ∈ A`.")

b.h(2, "The file so far")
b.p("These lines follow `end ZFCSet` in `Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean`. Inside the "
    "namespace `Aim` the file now writes `ZFCSet` where the last part wrote `Aim.ZFCSet`. The two "
    "mean the same.")
b.code("""
axiom Extensionality (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B

example (A B : ZFCSet) :
    (∀ x : ZFCSet, x ∈ A ↔ x ∈ B) → A = B := by
  intro h
  exact Extensionality A B h

axiom EmptySet : ZFCSet

axiom emptySetNoMembers (x : ZFCSet) : ¬ x ∈ EmptySet

noncomputable instance : EmptyCollection ZFCSet where
  emptyCollection := EmptySet

example (A : ZFCSet) : A ∉ EmptySet := by
  intro h
  have hcontra := emptySetNoMembers A
  contradiction

example (A : ZFCSet) : ∀ x : ZFCSet, x ∈ EmptySet → x ∈ A := by
  intro x hx
  exact False.elim (emptySetNoMembers x hx)
""")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
n = 3
for k in range(n):
    part = sty[k * len(sty) // n:(k + 1) * len(sty) // n]
    io.open(os.path.join(OUT, "style-%d.json" % (k + 1)), "w", encoding="utf-8").write(dump(part))
    print("style-%d.json" % (k + 1), len(part), "requests")
print("end", b.end)

# every code line shown must be in FirstAxioms.lean (indentation aside)
src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in io.open(os.path.join(here, "FirstAxioms.lean"), encoding="utf-8").read().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S) + re.findall(r'b\.code\("([^"\n]+)"\)', src)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
print("code lines not in FirstAxioms.lean:", missing)
