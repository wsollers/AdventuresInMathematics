# -*- coding: utf-8 -*-
"""The part "The Union Axiom" of "Set Theory Notes".
Every Lean line is in Union.lean beside this file.
Run:  python add_union.py <index of the document's final newline>
      (the last paragraph of the document must be empty)
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

b.h(1, "The Union Axiom")
b.p("The fourth axiom is union. The union of ZFC is a little different from the one met first in "
    "school. It takes one set, not two.")

b.h(2, "The union of one set")
b.p("The familiar union is A ∪ B, the union of two sets. The primitive union of ZFC is written ⋃A and "
    "read “the union of A”. It is a unary operation: it takes a single set A, whose members are "
    "themselves sets, and collects the members of those members into one set. It flattens A by one "
    "level. Enderton calls ⋃A “a melting pot into which all members of A are dumped” (p. 24).")

b.h(2, "An example on paper")
b.p("Take three sets, and then the set F whose members are those three.")
b.code("""
A = {1, 2, 3}
B = {3, 4, 5}
C = {5, 6, 7}

F = {A, B, C}
  = {{1, 2, 3}, {3, 4, 5}, {5, 6, 7}}
""")
b.p("The unary union collects the members of the members of F.")
b.code("""
               F
       +-------+-------+
       A       B       C
     / | \\   / | \\   / | \\
    1  2  3 3  4  5 5  6  7

⋃F = {1, 2, 3, 4, 5, 6, 7}
""")
b.p("Three things to notice.")
b.p("**No duplication.** 3 belongs to A and to B, and 5 belongs to B and to C. Each is in ⋃F once. "
    "This is not a rule added to union. A set does not count its members: by extensionality, a set "
    "is settled by which things belong to it.")
b.p("**One level.** The members of ⋃F are the members of A, B and C. The sets A, B and C are not "
    "themselves members of ⋃F. The union removes one level of braces and no more: ⋃{{{1}}} = {{1}}.")
b.p("**The numbers stand in for sets.** In ZFC every object is a set, and we have not built the "
    "numbers yet. Read 1 to 7 as seven different sets whose own members do not matter here.")

b.h(2, "The axiom of union")
b.p("For every set, there is a set whose members are exactly the members of its members.")
b.box("Axiom", "4 — Union",
      "Let A be a set. Then there exists a set B such that, for every set x, x ∈ B if and only if x "
      "belongs to some member of A.\n"
      "∀A ∃B ∀x (x ∈ B ↔ ∃b (b ∈ A ∧ x ∈ b))")
b.p("(Enderton, p. 24.) Enderton meets union twice. On p. 18 a preliminary form of the axiom gives "
    "the union a ∪ b of two sets. On p. 24 he replaces it with the form above, because the union of "
    "infinitely many sets cannot be reached by repeating a ∪ b. Our file states the form of p. 24 "
    "only. The last section of this part shows that nothing is lost.")

b.h(2, "The symbol ⋃: a class of our own")
b.p("For `∈` and `∅`, Lean already had a type class that holds the symbol, and we supplied an "
    "instance. For `⋃` core Lean has none. The symbol is defined in Mathlib, which this project does "
    "not use. So this time we declare the class ourselves, and then the instance.")
b.code("""
class UnaryUnion (α : Type u) where
  unaryUnion : α → α

scoped prefix:110 "⋃ " => UnaryUnion.unaryUnion
""")
b.note("Declaring a class",
       "`class UnaryUnion (α : Type u) where` declares a type class: a list of operations that a "
       "type `α` may supply. This one has a single field, `unaryUnion : α → α`, an operation that "
       "takes one `α` and gives one `α`. The class is written for a type at any level, so here "
       "`Type u` is used on purpose, and the line `universe u` stays in the file for it.")
b.note("Prefix notation",
       "`prefix` declares a symbol written in front of its argument: `⋃ A` now means "
       "`UnaryUnion.unaryUnion A`. The number `110` is the precedence. It is higher than that of "
       "`∈`, so `x ∈ ⋃ A` is read as x ∈ (⋃ A). `scoped` keeps the notation inside the namespace "
       "`Aim` and wherever `Aim` is opened.")
b.p("Next we say that the sets have such an operation.")
b.code("""
axiom zfcUnaryUnion : UnaryUnion ZFCSet

attribute [instance] zfcUnaryUnion
""")
b.p("The first line declares by axiom that `ZFCSet` has a unary union: an operation from sets to "
    "sets, about which nothing is known yet. The second line registers it as the instance, so that "
    "Lean accepts `⋃ A` when A is a set.")
b.note("Instance by attribute",
       "`attribute [instance] name` registers a declaration that already exists as a type class "
       "instance. It does what the keyword `instance` does. The keyword `instance` introduces a "
       "definition, and here the declaration is an `axiom`, so the two steps are written apart. No "
       "`noncomputable` is needed: an axiom is not a definition, and Lean makes no code for it.")

b.h(2, "The axiom in Lean")
b.code("""
axiom Union :
    ∀ A : ZFCSet, ∀ x : ZFCSet,
      x ∈ ⋃A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B
""")
b.p("Read: for every set A and every set x, x ∈ ⋃A if and only if there exists a set B such that "
    "B ∈ A and x ∈ B. `∧` is “and”.")
b.p("Compare this with the box. Enderton's axiom says that a set B with the property exists. Our "
    "file has two axioms in its place: `zfcUnaryUnion` gives the operation `⋃`, and `Union` gives its "
    "membership rule. Enderton's statement follows from ours, because for a given A the set ⋃A is "
    "the B that he asks for.")
b.p("This is the way the empty set was handled: a name first, then its property. Pairing went the "
    "other way: “there exists” first, then `Classical.choose` to get a name. Here nothing has to be "
    "chosen, and the membership rule of `⋃ A` is an axiom, with no theorem like `mem_pair` in "
    "between.")

b.h(2, "An example in Lean")
b.code("""
example (A x : ZFCSet) :
    x ∈ ⋃ A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B := by
  exact Union A x
""")
b.p("In English: let A and x be sets. Then x ∈ ⋃A if and only if x belongs to some member of A.")
b.p("The proof applies the axiom to A and x. The statement is the axiom itself, so the example shows "
    "the notation at work and proves nothing new.")

b.h(2, "Why pairing came first: the union of two sets")
b.p("The familiar union is now within reach. Let a and b be sets. Pairing gives the set {a, b}, and "
    "the union axiom gives ⋃{a, b}. Its members are the sets that belong to some member of {a, b}, "
    "that is, to a or to b. So ⋃{a, b} is a ∪ b (Enderton, p. 24). This is why the preliminary form "
    "of p. 18 can be dropped, and it is what the comment above the axiom in the file says.")
b.p("Two small cases from the same page: ⋃{a} = a and ⋃∅ = ∅. None of the three is in the file yet. "
    "Each can be stated as a theorem and proved from the four axioms so far.")

b.h(2, "The file so far")
b.p("These lines follow the example about the pair.")
b.code("""
class UnaryUnion (α : Type u) where
  unaryUnion : α → α

scoped prefix:110 "⋃ " => UnaryUnion.unaryUnion

axiom zfcUnaryUnion : UnaryUnion ZFCSet

attribute [instance] zfcUnaryUnion

axiom Union :
    ∀ A : ZFCSet, ∀ x : ZFCSet,
      x ∈ ⋃A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B

example (A x : ZFCSet) :
    x ∈ ⋃ A ↔ ∃ B : ZFCSet, B ∈ A ∧ x ∈ B := by
  exact Union A x
""")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)
n = 40
for i in range(0, len(sty), n):
    io.open(os.path.join(OUT, "style-%d.json" % (i // n + 1)), "w", encoding="utf-8").write(dump(sty[i:i + n]))
print("style files", (len(sty) + n - 1) // n)

# every code line shown must be in Union.lean (indentation aside)
src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in io.open(os.path.join(here, "Union.lean"), encoding="utf-8").read().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip().replace("\\\\", "\\") not in lean]
print("code lines not in Union.lean:", missing)
