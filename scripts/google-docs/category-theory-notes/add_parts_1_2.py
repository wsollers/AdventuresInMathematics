# -*- coding: utf-8 -*-
"""Parts one and two of "Category Theory Notes": the metagraph, and the
metacategory with Identity and Composition, for the Lean file as it stood
on 19 December 2026. Part three follows from add_part_3.py.
Every Lean line shown is checked against Aim/CategoryTheory/MetaCategory.lean.
Run:  python add_parts_1_2.py <index of the first heading> <index of the final newline>
      Everything from the first index up to the final newline is deleted first.
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT, lean_block
from docgen import Builder, dump

START, LAST = int(sys.argv[1]), int(sys.argv[2])
b = Builder(START)

# ---------------------------------------------------------------- part one
b.h(1, "The Metagraph: Objects and Arrows")
b.p("Category theory is built here from first principles, in the order of Mac Lane's first chapter. "
    "Mac Lane begins by describing categories through axioms alone, “without using any set theory” "
    "(p. 7), and before the axioms he sets down a simpler notion, the metagraph. The metagraph is "
    "where the language of category theory starts: every later statement about categories is "
    "written in its words. This part states the definition and then records how the Lean file "
    "models it.")

b.h(2, "Two primitive notions")
b.p("A metagraph consists of objects and arrows. The definition does not say what an object is, or "
    "what an arrow is. They are primitive notions: words that are used and not defined.")
b.p("Set theory began in the same way. Enderton's system has two primitive notions, set and member. "
    "Other concepts are defined from them, the two themselves stay undefined, and what is known "
    "about them is what the axioms say (Enderton, p. 11). An element of a set is opaque in just "
    "this sense: nothing is known of it but what the axioms give. So it is with objects and arrows. "
    "What is known about them is what the definition says, and it says one thing: every arrow has a "
    "domain and a codomain, and each of these is an object.")

b.h(2, "The definition")
b.box("Definition", "1.1 — Metagraph",
      "A metagraph consists of objects a, b, c, … and arrows f, g, h, …, together with two operations.\n"
      "Domain assigns to each arrow f an object, written dom f.\n"
      "Codomain assigns to each arrow f an object, written cod f.")
b.p("__Mac Lane, Categories for the Working Mathematician, 2nd ed., chapter I, §1, p. 7.__")
b.p("An arrow f with dom f = a and cod f = b is written f : a → b, and it is drawn as an arrow that "
    "starts at a and ends at b. Mac Lane also calls the domain of an arrow its source and the "
    "codomain its target (p. 7).")
b.p("**What the definition does not ask.** Nothing here composes two arrows, and no object has an "
    "identity arrow. Both come in the next part. A metagraph is only a supply of objects and "
    "arrows in which every arrow has a place where it starts and a place where it ends.")
b.p("**Two small ones.** Mac Lane draws two finite graphs (p. 7).")
b.p("• → • → •")
b.p("The first has three objects and two arrows. The codomain of the first arrow is the domain of "
    "the second.")
b.p("• ⇉ •")
b.p("The second has two objects and two arrows. Both arrows start at the first object and both end "
    "at the second.")
b.p("**Parallel arrows are allowed.** Two arrows with the same domain and the same codomain are "
    "called parallel arrows (p. 11). The second picture shows that the definition allows them. So "
    "an arrow is not fixed by its domain and its codomain: two different arrows may agree in both.")

b.h(2, "A universe")
b.p("The code is in `Aim/CategoryTheory/MetaCategory.lean`. Everything in it is declared inside a "
    "namespace of its own, `Aim.MetaCategory`; the last part of these notes says why. The file "
    "begins, as is standard in the project, by naming a universe level.")
b.code("universe u")
b.note("Universes",
       "In Lean every type is itself a member of a larger type, called a universe: `Nat : Type`, then "
       "`Type : Type 1`, and so on upward. `universe u` names a level, and `Type u` is the universe at "
       "that level. `Type (u + 1)` is the next one up, and `Type u` is one of its members. A "
       "declaration that mentions `u` exists once for every level.")
b.p("The set theory notes put all sets in the single universe `Type`, because ZFC has one universe of "
    "sets. Here the level is left open, because the objects of this file are themselves types, as "
    "the next section shows, and Lean has types at every level.")

b.h(2, "Objects in Lean")
b.p("The file gives a name to the type of objects, and two more names for the same type.")
b.code("""
abbrev Object := Type u
abbrev Source := Object
abbrev Target := Object
""")
b.note("Abbreviations",
       "`abbrev` gives something a second name. Lean treats the two names as the same everywhere, and "
       "it sees through the new name without being asked. So `Object` can be written wherever "
       "`Type u` is meant.")
b.p("Read the first line: `Object` is another name for `Type u`. So in this file an object is a type "
    "at level `u`. `Nat` is an object, and so is `Bool`. The type of all objects lives one universe "
    "up, in `Type (u + 1)`; Lean works that out, and it is not written.")
b.p("Read the next two lines: `Source` and `Target` are two more names for the type of objects. They "
    "record what a source is and what a target is, namely an object.")
b.p("**Compare with the definition.** In Definition 1.1 the word object is left open. Here it is "
    "filled in: an object is a type. That is one way to read the definition among many. It is close "
    "to Mac Lane's first example, the metacategory of sets, whose objects are all sets (p. 8), with "
    "types in the place of sets. The set theory notes went the other way. There the primitive "
    "notion was declared by `axiom ZFCSet : Type`, and Lean was told nothing more about it. An "
    "`abbrev` tells Lean exactly what the name stands for.")

b.h(2, "Arrows in Lean")
b.p("An arrow is defined as a structure that serves to associate a source object with a target "
    "object.")
b.code("""
structure Arrow : Type (u + 1) where
  source : Source
  target : Target
""")
b.note("Declaring a structure",
       "`structure Name where` declares a bundle of named fields, each written as a name, a colon and "
       "a type. To give a value is to give every field: `{ source := Nat, target := Bool }`, or "
       "shorter `⟨Nat, Bool⟩`. For a value `a`, `a.source` is its first field. Two values with the "
       "same fields are the same value.")
b.p("Read: an `Arrow` has two fields, an object called `source` and an object called `target`. For an "
    "arrow `a`, `a.source` is the object where it starts and `a.target` is the object where it ends.")
b.p("These two fields are the operations of Definition 1.1. `Arrow.source` takes an arrow and gives "
    "back an object: it is Domain. `Arrow.target` is Codomain.")
b.p("The header says that the structure lives in `Type (u + 1)`. It has to be written here. A field "
    "of an arrow holds a type at level `u`, so the structure sits one level higher, and the level "
    "is hidden from Lean behind the name `Source`. Without the header Lean gives no error; it "
    "takes the level to be 0 and puts `Arrow` in `Type 1`.")
b.p("**Compare with the definition.** In Definition 1.1 an arrow has a domain and a codomain, and "
    "nothing more is said of it. Here an arrow is its source and its target, and nothing else. Two "
    "arrows with the same source and the same target are therefore the same arrow. So this "
    "structure has no parallel arrows: of the two pictures above it can hold the first, and of the "
    "second it holds one arrow where the picture has two. From one object to another there is at "
    "most one arrow. A category with that property Mac Lane calls a preorder (p. 11). For parallel "
    "arrows an arrow needs something besides its two ends to tell it from the other.")

b.h(2, "The metagraph as a class")
b.p("A metagraph is declared as a class that holds the objects under discussion and the arrows "
    "under discussion.")
b.code("""
abbrev Objects := List Object
abbrev Arrows := List Arrow

class Metagraph : Type (u + 1) where
  objects : Objects
  arrows : Arrows
""")
b.note("Lists",
       "`List α` is the type of finite lists of members of `α`, written `[a, b, c]`. A list has an "
       "order, and it may hold the same member more than once.")
b.note("Declaring a class",
       "`class Name where` is written like a structure, and it is one. The difference is that Lean can "
       "also look up a value of a class by itself, where a declaration asks for it in square "
       "brackets.")
b.p("Read: `Objects` is the type of lists of objects, and `Arrows` is the type of lists of arrows. A "
    "`Metagraph` is given by two fields, a list of objects called `objects` and a list of arrows "
    "called `arrows`. The header is needed for the same reason as on `Arrow`.")
b.p("**Compare with the definition.** The class holds the objects and the arrows, and each listed "
    "arrow carries its source and its target. Three things differ from Definition 1.1. A list is "
    "finite, and the definition sets no limit on how many objects or arrows there are. Nothing in "
    "the class requires the source and the target of a listed arrow to be among the listed "
    "objects: Lean accepts a metagraph with no objects and the arrow `⟨Nat, Bool⟩`. And a list may "
    "hold the same arrow twice, but that is one arrow written twice, not two parallel arrows.")

b.h(2, "Two functions named Domain and Codomain")
b.code("""
/-- Return `a` with domain `O`, keeping its codomain. -/
def Metagraph.Domain (O : Object) (a : Arrow) : Arrow :=
  { a with source := O }

/-- Return `a` with codomain `O`, keeping its domain. -/
def Metagraph.Codomain (O : Object) (a : Arrow) : Arrow :=
  { a with target := O }
""")
b.note("Doc comments",
       "A comment written `/-- … -/` directly above a declaration is attached to it. Lean shows it "
       "when the cursor rests on the name.")
b.note("Changing one field",
       "`{ a with source := O }` is the structure `a` with the field `source` replaced by `O` and "
       "every other field kept.")
b.p("Read: `Metagraph.Domain` takes an object `O` and an arrow `a` and gives back an arrow, namely "
    "`a` with its source replaced by `O`. So `Metagraph.Domain Nat ⟨Bool, Int⟩` is `⟨Nat, Int⟩`. "
    "`Metagraph.Codomain` does the same for the target.")
b.p("The name begins with `Metagraph.`, but the function takes no metagraph. It is defined on all "
    "objects and all arrows of the file.")
b.p("**Compare with the definition.** These are not the Domain and Codomain of Definition 1.1. The "
    "operation of the definition takes an arrow and gives back an object, and it changes nothing. "
    "In this file that operation is `Arrow.source`. `Metagraph.Domain` takes an arrow and gives "
    "back another arrow.")

# ---------------------------------------------------------------- part two
b.h(1, "The Metacategory: Identity and Composition")
b.p("Two more operations are added to the metagraph. Identity assigns to each object an arrow that "
    "has that object as both its source and its target. Composition makes a new arrow out of two "
    "arrows. Mac Lane gives the metagraph that has these two operations a name of its own: it is a "
    "metacategory (p. 7).")

b.h(2, "The definition")
b.box("Definition", "2.1 — Metacategory",
      "A metacategory is a metagraph with two additional operations.\n"
      "Identity assigns to each object a an arrow id a : a → a, also written 1ₐ.\n"
      "Composition assigns to each pair of arrows ⟨g, f⟩ with dom g = cod f an arrow g ∘ f, called "
      "their composite, with g ∘ f : dom f → cod g.\n"
      "The two operations are subject to two axioms, associativity and the unit law.")
b.p("__Mac Lane, Categories for the Working Mathematician, 2nd ed., chapter I, §1, p. 7.__")
b.p("**Identity.** Every object a has an arrow of its own, id a, which starts at a and ends at a.")
b.p("**Composition.** Two arrows can be composed only when they meet: the second must start where "
    "the first ends. Given f : a → b and g : b → c, the composite g ∘ f is an arrow from a to c.")
b.p("a → b → c")
b.p("**The order of writing.** The composite is written g ∘ f and read “g after f”. The arrow that "
    "comes first is written on the right. The source of g ∘ f is the domain of f, and its target is "
    "the codomain of g.")
b.p("**The axioms.** A metacategory is more than the two operations. They must satisfy "
    "associativity and the unit law (pp. 7–8). The two axioms are stated in the next part.")

b.h(2, "Identity in Lean")
b.code("""
/-- The identity arrow from `O` to itself. -/
def Identity (O : Object) : Arrow :=
  { source := O, target := O }

/-- The identity arrows in the order of the given objects. -/
def Identities (objects : Objects) : Arrows :=
  objects.map Identity
""")
b.p("Read: `Identity O` is the arrow whose source is `O` and whose target is `O`. "
    "`Identities` takes a list of objects and gives the list of their identity arrows, in "
    "the same order; `objects.map f` applies `f` to each member of the list.")
b.p("**Compare with the definition.** This agrees with Definition 2.1: the identity of `O` is an "
    "arrow from `O` to `O`. Because an arrow of this file is its two ends, it is also the only "
    "arrow from `O` to `O`.")

b.h(2, "Composition in Lean")
b.code("""
/-- Return the arrow from the source of `f` to the target of `g`.
This operation does not check that `f.target = g.source`. -/
def Composition (f g : Arrow) : Arrow :=
  { source := f.source, target := g.target }
""")
b.p("Read: `Composition f g` is the arrow that starts where `f` starts and ends where `g` "
    "ends.")
b.p("**Compare with the definition.** Two things differ.")
b.p("The order. In `Composition f g` the arrow that comes first is the first argument. "
    "Mac Lane writes the same composite g ∘ f, with the first arrow on the right. So "
    "`Composition f g` is g ∘ f, not f ∘ g. If the sign ∘ is put on this function later, "
    "one of the two orders has to be chosen, and the book's is g ∘ f.")
b.p("The condition. In Definition 2.1 the composite exists only when dom g = cod f. The Lean "
    "function composes any two arrows, as its comment says. "
    "`Composition ⟨Nat, Bool⟩ ⟨String, Int⟩` is `⟨Nat, Int⟩`, though the first arrow ends "
    "at `Bool` and the second starts at `String`.")

# "The file so far" is the last section of part three (add_part_3.py).

ins, sty = b.requests()
ins = [{"deleteContentRange": {"range": {"startIndex": START, "endIndex": LAST}}}] + ins
N = int(sys.argv[3]) if len(sys.argv) > 3 else 5
out = [("batch-insert.json", ins), ("batch-style.json", sty)]
out += [("style-%d.json" % (k + 1), sty[k * len(sty) // N:(k + 1) * len(sty) // N]) for k in range(N)]
for name, reqs in out:
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    asc = name.replace(".json", ".ascii.json")
    import json
    io.open(os.path.join(OUT, asc), "w", encoding="ascii").write(
        json.dumps(reqs, ensure_ascii=True, separators=(",", ":")))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)

src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in lean_block().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S) + re.findall(r'b\.code\("([^"\n]+)"\)', src)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
print("code lines not in MetaCategory.lean:", missing)
