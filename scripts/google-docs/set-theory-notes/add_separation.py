# -*- coding: utf-8 -*-
"""The part "The Subset Axioms: Separation" of "Set Theory Notes".
Every Lean line is in Separation.lean beside this file.
Run:  python add_separation.py <index of the document's final newline>
      (the last paragraph of the document must be empty)
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

PREDICATES = """
/-- The set is empty. -/
def isEmpty : Predicate :=
  fun x => x = EmptySet

/-- The set is nonempty. -/
def isNonempty : Predicate :=
  fun x => x ≠ EmptySet

/-- The set contains the empty set. -/
def containsEmpty : Predicate :=
  fun x => EmptySet ∈ x

/-- The set belongs to itself. -/
def isSelfMember : Predicate :=
  fun x => x ∈ x

/-- The set does not belong to itself. -/
def isNotSelfMember : Predicate :=
  fun x => x ∉ x

/-- The set is transitive. -/
def isTransitive : Predicate :=
  fun x => ∀ y : ZFCSet, y ∈ x → y ⊆ x
"""
AXIOM = """
axiom Separation (property : Predicate) (A : ZFCSet) :
  ∃ B : ZFCSet, ∀ x : ZFCSet, x ∈ B ↔ x ∈ A ∧ property x
"""
EXAMPLE = """
example (A : ZFCSet) :
    ∃ B : ZFCSet, ∀ x : ZFCSet,
      x ∈ B ↔ x ∈ A ∧ x ∉ x := by
  exact Separation isNotSelfMember A
"""

b.h(1, "The Subset Axioms: Separation")
b.p("The sixth axiom is different in kind. It is not one axiom. It is one axiom for each formula, "
    "so there are infinitely many. This part shows how a single Lean declaration holds them all.")

b.h(2, "Why not every condition gives a set")
b.p("Pairing, union and power set each build one set by one rule. It is tempting to ask for the "
    "general rule: for any condition, the set of all x that satisfy it. That rule is false. The "
    "condition x = x would give a set to which every set belongs, and in our picture of sets there "
    "is none (Enderton, p. 20). All that can be said in general is that the things satisfying a "
    "condition form a class.")
b.p("What is safe is to start from a set we already have and keep the members that satisfy the "
    "condition. A class that is included in a set is itself a set (Enderton, p. 20). The subset "
    "axioms say this.")

b.h(2, "The axioms on paper")
b.box("Axiom", "6 — Subset Axioms (Separation)",
      "For each formula φ(x) that does not contain B, the following is an axiom. Let A be a set. "
      "Then there exists a set B such that, for every set x, x ∈ B if and only if x ∈ A and φ(x).\n"
      "∀A ∃B ∀x (x ∈ B ↔ x ∈ A ∧ φ(x))")
b.p("(Enderton, p. 21, where the set A is called c.)")
b.p("**B is a subset of A.** Every member of B is a member of A. This is where the name “subset "
    "axioms” comes from. The other name, separation, translates Zermelo's word Aussonderung: the "
    "members that satisfy φ are separated out of A.")
b.p("**B is unique**, by extensionality, so it has a name: {x ∈ A | φ(x)}.")
b.p("**The formula may mention other sets.** They are called parameters. Enderton's two examples "
    "(p. 21) each have one. With the formula x ∈ a, the axiom gives {x ∈ c | x ∈ a}, the "
    "intersection of c and a. With the formula t ∉ B, it gives {t ∈ A | t ∉ B}, the sets in A that "
    "are not in B.")
b.p("**What counts as a formula.** A formula is built from the two simplest statements, x ∈ y and "
    "x = y, with “not”, “and”, “or”, “implies”, “if and only if”, “for all” and “there exists” "
    "(Enderton, p. 22). A condition in loose English is not a formula. This keeps out conditions "
    "that have no exact meaning.")

b.h(2, "A formula is a predicate")
b.p("A formula with x left open is true of some sets and false of others. In Lean such a thing is "
    "a function: it takes a set and gives a proposition. Its type is `ZFCSet → Prop`. The file "
    "gives this type a name.")
b.code("abbrev Predicate := ZFCSet → Prop")
b.note("Abbreviations",
       "`abbrev` gives a type a second name. Lean treats the two names as the same type "
       "everywhere, so `Predicate` can be written wherever `ZFCSet → Prop` is meant.")
b.p("Six predicates follow in the file. Each is one condition that a set may or may not satisfy.")
b.code(PREDICATES)
b.p("Read `isEmpty`: it is the function that takes a set x and gives the statement x = ∅. "
    "`fun x => …` is the function notation met in “Starting Out”. The last one, `isTransitive`, "
    "uses “for all” and `⊆`: x is transitive when every member of x is a subset of x.")
b.note("A definition that is a function",
       "`def isEmpty : Predicate := fun x => x = EmptySet` names a function. It could also be "
       "written with the argument on the left, `def isEmpty (x : ZFCSet) : Prop := x = EmptySet`. "
       "The two are the same. Either way, `isEmpty A` is the statement `A = EmptySet`.")
b.p("Each of these is a formula in Enderton's sense, and each gives one subset axiom. There is no "
    "end to the predicates that can be written, and that is the infinite family.")

b.h(2, "The axiom in Lean")
b.p("The whole family is one declaration, because the predicate is an argument.")
b.code(AXIOM)
b.p("Read: for every predicate `property` and every set A there exists a set B such that, for "
    "every set x, x ∈ B if and only if x ∈ A and `property x`.")
b.p("`property` is a variable, as A is. Applying the axiom to one predicate gives one of "
    "Enderton's axioms: `Separation isTransitive A` says that the transitive members of A form a "
    "set.")
b.p("**The condition “φ does not contain B” needs no words in Lean.** The predicate is given "
    "before B is introduced, so it cannot mention B.")
b.p("**Parameters need no words either.** A predicate may mention any set that is at hand. For "
    "Enderton's intersection the predicate is `fun x => x ∈ a`.")

b.h(2, "What the Lean axiom adds")
b.p("The Lean axiom is stronger than the axioms of the book. Enderton's φ must be a formula of the "
    "formal language. `Predicate` holds every function from sets to propositions, and that is "
    "more. Nothing of the book is lost: every formula can be written as a predicate.")
b.p("To match the book exactly, formulas would have to be built as a type of their own, with a "
    "definition of when a formula holds. The comment above `Predicate` in the file records that we "
    "do not do this.")

b.h(2, "An example: the sets that are not members of themselves")
b.code(EXAMPLE)
b.p("In English: let A be a set. Then there exists a set B such that, for every set x, x ∈ B if "
    "and only if x ∈ A and x ∉ x.")
b.p("The proof applies the axiom to the predicate `isNotSelfMember` and the set A. The axiom then "
    "speaks of `isNotSelfMember x`, and the statement speaks of x ∉ x. Lean accepts one for the "
    "other.")
b.note("Seeing through a definition",
       "When `exact` compares what is given with what is wanted, Lean opens definitions by itself. "
       "`isNotSelfMember x` is by definition `x ∉ x`, so the two statements are the same to Lean "
       "and no rewriting step is needed.")
b.p("This B is the set Enderton uses for his first theorem from these axioms (Theorem 2A, p. 22): "
    "there is no set to which every set belongs. In full: let A be a set. Then there exists a set "
    "B such that B ∉ A. The theorem is not in the file yet.")

b.h(2, "The file so far")
b.p("These lines follow the second example about the power set. The two longer comments are left "
    "out.")
b.code("abbrev Predicate := ZFCSet → Prop\n" + PREDICATES.rstrip("\n") + "\n" + AXIOM.rstrip("\n") + "\n" + EXAMPLE)

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)
n = 44
for i in range(0, len(sty), n):
    io.open(os.path.join(OUT, "style-%d.ascii.json" % (i // n + 1)), "w").write(
        __import__("json").dumps(sty[i:i + n], ensure_ascii=True, separators=(",", ":")))
print("style files", (len(sty) + n - 1) // n)
io.open(os.path.join(OUT, "batch-insert.ascii.json"), "w").write(
    __import__("json").dumps(ins, ensure_ascii=True, separators=(",", ":")))

# every code line shown must be in Separation.lean (indentation aside)
lean = [l.strip() for l in io.open(os.path.join(here, "Separation.lean"), encoding="utf-8").read().split("\n")]
shown = [bl[1] for bl in b.blocks if bl[0] == "code"]
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
long = [l for blk in shown for l in blk.split("\n") if len(l) > 74]
print("code lines not in Separation.lean:", missing, "over 74:", long)
