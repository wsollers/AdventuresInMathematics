# -*- coding: utf-8 -*-
"""Part four of "Category Theory Notes": the axioms of a category as an
interpretation within set theory (Mac Lane, chapter I, §2, p. 10), entered
on 19 December 2026. It has no Lean yet: the user chose that day to wait
for the project's map interface ("Wait for maps").
Run:  python add_part_4.py <index where the part starts> <index of the final newline> [N]
      What stands between the two indices is deleted first. To add the part
      at the end of the document give the index of the final newline twice.
It is also written by  add_part_3.py ... tail+4.
"""
import io, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

CITE = "__Mac Lane, Categories for the Working Mathematician, 2nd ed., chapter I, §2, %s.__"


def part4(b):
    b.h(1, "Categories: The Axioms in Set Theory")
    b.p("§2 of the book begins category theory proper. A category, as distinguished from a "
        "metacategory, is an interpretation of the same axioms within set theory (p. 10). The "
        "objects are gathered into a set and so are the arrows. Each operation becomes a function "
        "between those sets, and each axiom becomes a statement about elements of them. This part "
        "states that interpretation, one piece at a time.")

    b.h(2, "A directed graph")
    b.box("Definition", "4.1 — Directed graph",
          "A directed graph consists of a set O, whose elements are called objects, a set A, whose "
          "elements are called arrows, and two functions\n"
          "dom : A → O and cod : A → O.")
    b.p(CITE % "p. 10, display (1)")
    b.p("This is the metagraph of Definition 1.1 told with sets. The two operations Domain and "
        "Codomain are now functions in the sense of set theory: each has the domain A and the "
        "codomain O. Mac Lane also calls a directed graph a diagram scheme.")

    b.h(2, "Composable pairs")
    b.box("Definition", "4.2 — Composable pairs",
          "For a directed graph, the set of composable pairs of arrows is\n"
          "A ×_O A = { ⟨g, f⟩ | g ∈ A, f ∈ A and dom g = cod f }.\n"
          "It is called the product over O.")
    b.p(CITE % "p. 10")
    b.p("It is a subset of the product A × A. In a pair ⟨g, f⟩ the arrow written first is the one "
        "applied second, as in g ∘ f. This set is what Axiom 3.5 becomes: there the condition "
        "dom g = cod f said which pairs have a composite, and here the pairs that meet it are "
        "collected into a set.")

    b.h(2, "A category")
    b.box("Definition", "4.3 — Category",
          "A category is a directed graph with two more functions,\n"
          "id : O → A, called identity, and ∘ : A ×_O A → A, called composition,\n"
          "that satisfy Axioms 4.4 to 4.7 below. The value of id at an object c is written id c, and "
          "the value of ∘ at a pair ⟨g, f⟩ is written g ∘ f.")
    b.p(CITE % "p. 10, display (2)")
    b.box("Axiom", "4.4 — The ends of an identity arrow",
          "For every a ∈ O,\n"
          "dom (id a) = a and cod (id a) = a.")
    b.p(CITE % "p. 10, display (3)")
    b.box("Axiom", "4.5 — The ends of a composite",
          "For every ⟨g, f⟩ ∈ A ×_O A,\n"
          "dom (g ∘ f) = dom f and cod (g ∘ f) = cod g.")
    b.p(CITE % "p. 10, display (3)")
    b.box("Axiom", "4.6 — Associativity",
          "For all f, g, k ∈ A with dom g = cod f and dom k = cod g,\n"
          "k ∘ (g ∘ f) = (k ∘ g) ∘ f.")
    b.p(CITE % "p. 10, which calls on axiom (1.1): §1, p. 7, equation (1)")
    b.box("Axiom", "4.7 — Unit law",
          "For every b ∈ O and all f, g ∈ A with cod f = b and dom g = b,\n"
          "(id b) ∘ f = f and g ∘ (id b) = g.")
    b.p(CITE % "p. 10, which calls on axiom (1.2): §1, p. 8, equation (2)")
    b.p("**What is the book's and what is ours.** Definitions 4.1 to 4.3 and Axioms 4.4 and 4.5 are "
        "on the page in this form; the two axioms are the three equations of display (3), which the "
        "book requires for all objects a ∈ O and all composable pairs ⟨g, f⟩ ∈ A ×_O A. For "
        "associativity and the unit law the page says only that axioms (1.1) and (1.2) hold. The "
        "quantifiers of Axioms 4.6 and 4.7 are ours. They put into set theory what §1 says with a "
        "picture: the configuration a → b → c → d of p. 7 becomes three arrows f, g, k with "
        "dom g = cod f and dom k = cod g, and the arrows f : a → b and g : b → c of p. 8 become "
        "cod f = b and dom g = b.")

    b.h(2, "Why each axiom can be stated")
    b.p("The function ∘ has a value only at a composable pair. So before an equation that contains "
        "∘ is read, each composite in it has to be checked.")
    b.p("**Associativity.** Take f, g, k as in Axiom 4.6. The pair ⟨g, f⟩ is composable because "
        "dom g = cod f, and ⟨k, g⟩ is composable because dom k = cod g. The pair ⟨k, g ∘ f⟩ is "
        "composable if dom k = cod (g ∘ f); by Axiom 4.5, cod (g ∘ f) = cod g, which is dom k. The "
        "pair ⟨k ∘ g, f⟩ is composable if dom (k ∘ g) = cod f; by Axiom 4.5, dom (k ∘ g) = dom g, "
        "which is cod f. So all four composites exist, and the axiom can ask that the two outer "
        "ones be equal.")
    b.p("**Unit law.** Take b, f, g as in Axiom 4.7. The pair ⟨id b, f⟩ is composable if "
        "dom (id b) = cod f; by Axiom 4.4, dom (id b) = b, which is cod f. The pair ⟨g, id b⟩ is "
        "composable if dom g = cod (id b); by Axiom 4.4, cod (id b) = b, which is dom g.")
    b.p("So Axioms 4.4 and 4.5 have to come first. They are what gives the other two a meaning.")

    b.h(2, "From the metacategory to the category")
    b.table(["Metacategory (§1)", "Category (§2)"],
            [["objects", "the elements of a set O"],
             ["arrows", "the elements of a set A"],
             ["the operations Domain and Codomain", "two functions dom, cod : A → O"],
             ["the operation Identity", "a function id : O → A"],
             ["the operation Composition, given for the pairs with dom g = cod f (Axiom 3.5)",
              "a function ∘ whose domain is the set A ×_O A (Definition 4.2)"],
             ["Axiom 3.4, the ends of an identity arrow", "Axiom 4.4"],
             ["Axiom 3.6, the ends of a composite", "Axiom 4.5"],
             ["Axiom 3.1, associativity", "Axiom 4.6"],
             ["Axiom 3.2, the unit law", "Axiom 4.7"]],
            [234, 234])
    b.p("**Five axioms become four.** Axiom 3.5 has no partner among the axioms of a category. What "
        "it said is now part of the data: the function ∘ is given with its domain, and that domain "
        "is the set of composable pairs. A pair outside that set has no composite because a "
        "function has no value outside its domain.")
    b.p("**In Lean.** This part has no Lean yet, and `CategoryTheory.lean` is still empty. It "
        "waits for the project's map interface, which is planned and not yet written. With it, O "
        "and A will be sets of the project, and dom, cod, id and ∘ will be maps between them, as in "
        "the definitions above.")


if __name__ == "__main__":
    START, LAST = int(sys.argv[1]), int(sys.argv[2])
    b = Builder(START)
    part4(b)
    ins, sty = b.requests()
    if LAST > START:
        ins = [{"deleteContentRange": {"range": {"startIndex": START, "endIndex": LAST}}}] + ins
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    out = [("p4-insert.json", ins), ("p4-style.json", sty)]
    out += [("p4-style-%d.json" % (k + 1), sty[k * len(sty) // N:(k + 1) * len(sty) // N]) for k in range(N)]
    for name, reqs in out:
        io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
        io.open(os.path.join(OUT, name.replace(".json", ".ascii.json")), "w", encoding="ascii").write(
            json.dumps(reqs, ensure_ascii=True, separators=(",", ":")))
        print(name, len(reqs), "requests", len(dump(reqs)), "chars")
    print("end", b.end)
