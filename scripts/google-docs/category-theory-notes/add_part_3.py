# -*- coding: utf-8 -*-
"""Part three of "Category Theory Notes": the two axioms of a
metacategory, commutative diagrams, the axioms as theorems in Lean, and
the move to MetaCategory.lean (19 December 2026). It replaces the
section "The file so far" that ended part two.
Every Lean line shown is checked against Aim/CategoryTheory/MetaCategory.lean.
Run:  python add_part_3.py <index where the part starts> <index of the final newline> [N]
or, for the paragraphs under Definition 3.3 only:
      python add_part_3.py <start of "The axioms as diagrams."> <final newline of "Not the order of composing."> 1 diagram-notes
"""
import io, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT, lean_block
from docgen import Builder, dump

START, LAST = int(sys.argv[1]), int(sys.argv[2])
ONLY_NOTES = len(sys.argv) > 4 and sys.argv[4] == 'diagram-notes'

def diagram_notes(b):
    """The paragraphs under Definition 3.3 (his note of 19 December 2026:
    one object may label two vertices, so the identity arrow is an edge)."""
    b.p("**The axioms as diagrams.** Associativity says that the diagram of f, g, k and their "
        "composites is commutative: every path from a to d gives the same arrow. The unit law says "
        "that the following diagram is commutative (p. 8). The edge in the middle is labelled with "
        "the identity arrow of b.")
    b.code(r"""
a -------f-------> b
  \                |  \
    \              |    \
      f          id b     g
        \          |        \
          \        v          \
            \----> b -----g----> c
""")
    b.p("**Reading the diagram.** There are four vertices and five edges, and two of the vertices "
        "are labelled b. From a to the lower b there are two paths: the edge f alone, and the edge f "
        "followed by the edge id b. Their composites are f and (id b) ∘ f, and the diagram says that "
        "they are equal. From the upper b to c there are two paths: the edge g alone, and the edge "
        "id b followed by the edge g. Their composites are g and g ∘ (id b). These are the two "
        "equations of Axiom 3.2. From a to c there are three paths, and by the two equations each "
        "gives g ∘ f.")
    b.p("**A vertex is not an object.** A vertex is a place in the picture, and the object is its "
        "label. The definition asks only that each vertex be labelled by an object, so the same "
        "object may label more than one vertex. The book does not say this in words; its diagram "
        "for the unit law does it. That is how the identity arrow appears in a diagram. One thinks "
        "of it as a loop from b back to b. Drawn between two vertices labelled b it is an ordinary "
        "edge, and it is one step of a path like any other edge. Every object has an identity "
        "arrow, so this can be done at any vertex.")
    b.p("**Why not a loop.** With one vertex b and a loop on it, the paths from b to b go round the "
        "loop once, twice, and so on, and a commutative diagram would ask that all of them give the "
        "same arrow. For the identity arrow that holds, by the unit law. For another arrow "
        "e : b → b it would ask that e ∘ e = e, which is not true of most arrows. With two vertices "
        "labelled b the diagram asks only for what is meant.")
    b.p("**Not the order of composing.** Commutative is a word about diagrams. It does not say that "
        "g ∘ f equals f ∘ g. No axiom asks that, and for most pairs of arrows only one of the two "
        "composites is defined: g ∘ f needs dom g = cod f, and f ∘ g needs dom f = cod g.")


if ONLY_NOTES:
    # Replace only the paragraphs under Definition 3.3: START is the index of
    # "The axioms as diagrams.", LAST the index of the newline that ends
    # "Not the order of composing."
    nb = Builder(START)
    diagram_notes(nb)
    ins, sty = nb.requests()
    ins = [{"deleteContentRange": {"range": {"startIndex": START, "endIndex": LAST}}}] + ins
    for name, reqs in (("dn-insert", ins), ("dn-style", sty)):
        io.open(os.path.join(OUT, name + ".json"), "w", encoding="utf-8").write(dump(reqs))
        io.open(os.path.join(OUT, name + ".ascii.json"), "w", encoding="ascii").write(
            json.dumps(reqs, ensure_ascii=True, separators=(",", ":")))
        print(name, len(reqs), "requests")
    print("end", nb.end)
    sys.exit(0)

b = Builder(START)
CITE = "__Mac Lane, Categories for the Working Mathematician, 2nd ed., chapter I, §1, %s.__"

b.h(1, "The Axioms: Associativity and the Unit Law")
b.p("Definition 2.1 ended by saying that Identity and Composition are subject to two axioms. This "
    "part states them. With them Mac Lane's account of the metacategory is complete: a "
    "metacategory is any interpretation that satisfies the axioms (p. 8). The whole of it is his "
    "way of introducing the mechanics of category theory before any set theory is used.")

b.h(2, "Associativity")
b.box("Axiom", "3.1 — Associativity",
      "For objects and arrows in the configuration a → b → c → d, with f : a → b, g : b → c and "
      "k : c → d,\n"
      "k ∘ (g ∘ f) = (k ∘ g) ∘ f.")
b.p(CITE % "p. 7, equation (1)")
b.p("**When the axiom speaks.** The axiom is about three arrows that meet head to tail. For such "
    "arrows both composites are defined, and the axiom says that they are equal. For arrows that "
    "do not meet there is no composite in the book, so there is nothing for the axiom to say. Mac "
    "Lane puts it that the associative law holds whenever it makes sense, that is, whenever the "
    "composites on the two sides are defined (p. 8).")
b.p("**What it allows.** Three arrows in a row can be composed in two ways: f with g first, or g "
    "with k first. The axiom says that the result is the same, so the composite can be written "
    "k ∘ g ∘ f without brackets.")

b.h(2, "The unit law")
b.box("Axiom", "3.2 — Unit law",
      "For all arrows f : a → b and g : b → c,\n"
      "(id b) ∘ f = f and g ∘ (id b) = g.")
b.p(CITE % "p. 8, equation (2)")
b.p("**What it says.** The identity arrow of b changes nothing when it is composed with an arrow "
    "that ends at b, or with an arrow that starts at b. Mac Lane adds that the identity arrow of "
    "an object is uniquely determined by these two equations (p. 8).")

b.h(2, "Commutative diagrams")
b.p("Mac Lane restates each axiom as a picture, and he names the property that the picture has.")
b.box("Definition", "3.3 — Commutative diagram",
      "A diagram has vertices, each labelled by an object, and directed edges, each labelled by an "
      "arrow.\n"
      "The diagram is commutative when any two paths of edges from one vertex to another give "
      "equal arrows, once the labels along each path are composed.")
b.p(CITE % "p. 8")
diagram_notes(b)

b.h(2, "The axioms in Lean")
b.p("In the book the two laws are axioms: they are required of every metacategory. In the Lean "
    "file `Identity` and `Composition` are two particular functions, so nothing is left to "
    "require. Each law is a statement about those two functions, true or false, and it is written "
    "as a theorem.")
b.code("""
/-- Associativity, Mac Lane (1), p. 7: `k ∘ (g ∘ f) = (k ∘ g) ∘ f`. -/
theorem composition_assoc (f g k : Arrow) :
    Composition (Composition f g) k =
      Composition f (Composition g k) := by
  rw [Composition]
  rw [Composition]
  rw [Composition]
  rw [Composition]

/-- Unit law, Mac Lane (2), p. 8, first equation: `1_b ∘ f = f` for
`f : a → b`. -/
theorem composition_identity (f : Arrow) :
    Composition f (Identity f.target) = f := by
  rw [Composition, Identity]

/-- Unit law, Mac Lane (2), p. 8, second equation: `g ∘ 1_b = g` for
`g : b → c`. -/
theorem identity_composition (g : Arrow) :
    Composition (Identity g.source) g = g := by
  rw [Composition, Identity]
""")
b.note("Theorems",
       "`theorem name (f : Arrow) : statement := by` declares a statement and begins its proof. What "
       "stands before the last colon is given. What stands after it is to be proved.")
b.note("Rewriting",
       "`rw [Composition]` rewrites the goal with the definition of `Composition`: an application "
       "`Composition f g` is replaced by the arrow that the definition gives. Several names can be "
       "given at once, as in `rw [Composition, Identity]`. After rewriting, `rw` tries to close the "
       "goal with `rfl`, which succeeds when the two sides compute to the same thing.")
b.p("Read the first: for any three arrows `f`, `g` and `k`, composing `f` with `g` and then with `k` "
    "gives the same arrow as composing `f` with the composite of `g` and `k`. Since "
    "`Composition f g` is the book's g ∘ f, the left side is k ∘ (g ∘ f) and the right side is "
    "(k ∘ g) ∘ f.")
b.p("Read the second: composing `f` with the identity arrow of its target gives `f` back. That is "
    "(id b) ∘ f = f, with b the codomain of f. Read the third: composing the identity arrow of the "
    "source of `g` with `g` gives `g` back. That is g ∘ (id b) = g, with b the domain of g.")
b.p("The three proofs rewrite with the definitions of `Composition` and `Identity`. After the "
    "rewriting the two sides of each equation are the same arrow, and Lean closes the goal.")
b.p("**Compare with the axioms.** Associativity is stated here for any three arrows, with no "
    "condition that they meet. In the book the condition is needed, because without it the "
    "composites do not exist. In this file `Composition` composes any two arrows, and its result "
    "keeps only the source of the first and the target of the second. So the two sides of the "
    "equation are defined for every `f`, `g` and `k`, and there is no condition to put on the "
    "other side of an “if and only if”.")
b.p("The unit law is where a condition does appear. The two theorems use the identity arrow of "
    "the right object: the target of `f`, the source of `g`. With the identity arrow of another "
    "object the equation is false: `Composition ⟨Nat, Bool⟩ (Identity Int)` is `⟨Nat, Int⟩`, not "
    "`⟨Nat, Bool⟩`. In this file `Composition f (Identity b) = f` holds exactly when "
    "`f.target = b`.")

b.h(2, "A file and a namespace of its own")
b.p("The two axioms end the metacategory. From here the notes turn to category theory proper, "
    "which begins in §2 of the book (p. 10). So that the two do not mix, everything above was "
    "moved into a file of its own, `Aim/CategoryTheory/MetaCategory.lean`, and into a namespace of "
    "its own.")
b.code("""
namespace Aim.MetaCategory

end Aim.MetaCategory
""")
b.note("Namespaces",
       "`namespace Aim.MetaCategory` and `end Aim.MetaCategory` put that prefix before every name "
       "declared between them. The full name of `Arrow` is `Aim.MetaCategory.Arrow`. Inside the "
       "namespace the short name is enough. Outside it the full name is written, or the namespace "
       "is opened with `open`.")
b.p("So the `Object`, `Arrow`, `Identity` and `Composition` of the metacategory will not collide "
    "with the same words when they are defined again for categories. The project keeps its "
    "mathematics directly in `namespace Aim` as a rule; this file is a recorded exception to it.")

b.h(2, "The file so far")
b.p("This is the whole of `MetaCategory.lean` below its opening comment.")
lean_src = lean_block().strip("\n")
b.code(lean_src)

ins, sty = b.requests()
ins = [{"deleteContentRange": {"range": {"startIndex": START, "endIndex": LAST}}}] + ins
N = int(sys.argv[3]) if len(sys.argv) > 3 else 3
out = [("p3-insert.json", ins), ("p3-style.json", sty)]
out += [("p3-style-%d.json" % (k + 1), sty[k * len(sty) // N:(k + 1) * len(sty) // N]) for k in range(N)]
for name, reqs in out:
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    io.open(os.path.join(OUT, name.replace(".json", ".ascii.json")), "w", encoding="ascii").write(
        json.dumps(reqs, ensure_ascii=True, separators=(",", ":")))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)

src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in lean_src.split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
print("code lines not in MetaCategory.lean:", missing)
