# -*- coding: utf-8 -*-
"""The part "Starting Out: A Namespace, a Universe, Sets and Membership" of
"Set Theory Notes". Every Lean line is in StartingOut.lean beside this file.
Run:  python add_starting_out.py <index of the document's final newline>
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]), fresh=False)

b.h(1, "Starting Out: A Namespace, a Universe, Sets and Membership")
b.p("This part sets up the Lean file before any axiom about sets is stated. It gives the project a "
    "namespace, says which universe the sets live in, declares the type of sets, and connects "
    "membership to the symbol "
    "`∈`. Each Lean feature is explained in a Lean note, set aside from the text, at the place where it "
    "is first needed.")

b.h(2, "The project namespace")
b.p("Every name in the project is declared inside one namespace, `Aim`, short for Adventures in "
    "Mathematics. This is good manners as well as good order: our names stay out of the way of Lean's "
    "own names and of every other library's.")
b.code("""
namespace Aim

-- everything in the project goes between these two lines

end Aim
""")
b.note("Namespaces",
       "`namespace Aim` opens a namespace and `end Aim` closes it. A name declared between the two "
       "lines gets the prefix `Aim.`, so a declaration called `ZFCSet` has the full name `Aim.ZFCSet`. "
       "Inside the namespace the short name is enough. Outside it, write the full name.")
b.p("**Note.** Mathlib, the mathematics library for Lean, already supplies a type `Set`, and this "
    "project has a typed `Set` of its own. We build sets again here on purpose: starting from the "
    "axioms lets us follow Enderton step by step.")

b.h(2, "A universe")
b.p("The type of sets has to live somewhere. In Lean every type lives in a universe, and we put the "
    "sets in the first one, `Type`.")
b.note("Universes",
       "In Lean every type is itself a member of a larger type, called a universe: `Nat : Type`, "
       "then `Type : Type 1`, and so on upward. `Type` is the first universe, and ordinary "
       "mathematical objects live there. Lean can also leave the level open: `universe u` names a "
       "level, and `Type u` is the universe at that level. A declaration made that way exists once "
       "for every level. We do not do that for sets, because ZFC has one universe of sets.")

b.h(2, "The type of sets")
b.p("Enderton's axiom system begins with two primitive notions, set and member. Other concepts are "
    "defined from these two, but the two themselves stay undefined. What we know about them is what "
    "the axioms say (Enderton, p. 11).")
b.p("In Lean the first primitive notion becomes a type whose members are the sets. We do not define "
    "this type. We declare, with the keyword `axiom`, that it exists, and we say nothing else about it.")
b.code("axiom ZFCSet : Type")
b.p("Read: there is a type `ZFCSet` in the universe `Type`. From here on, “`A` is a set” is written "
    "`A : ZFCSet`.")

b.h(2, "A namespace for the ZFC development")
b.p("Inside `Aim` we open a second namespace, to hold everything that belongs to ZFC sets. It has the "
    "same name as the type. That is the rule of the project: a namespace inside `Aim` is named after "
    "a type and holds that type's own operations.")
b.code("""
namespace ZFCSet

end ZFCSet
""")
b.p("A name declared here has the full name `Aim.ZFCSet.` followed by its short name. The membership "
    "relation of the next section is `Aim.ZFCSet.Mem`.")

b.h(2, "Membership, the primitive relation")
b.p("The second primitive notion is membership. It is also declared by an axiom and not defined.")
b.code("axiom Mem (x A : Aim.ZFCSet) : Prop")
b.p("Read: for sets `x` and `A`, `Mem x A` is a statement. We read it as “`x` is a member of `A`”. "
    "Nothing is assumed yet about when it holds. The axioms of set theory will do that.")

b.h(2, "The symbol ∈")
b.p("We want to write `x ∈ A`, as Enderton does, and not `Mem x A`. Lean has a type class for exactly "
    "this.")
b.note("Type classes",
       "A type class is a named list of operations that a type may supply. Lean's class `Membership` "
       "lists one operation, `mem`. The notation `a ∈ A` is defined once, for all types, to mean "
       "`Membership.mem A a`. An `instance` supplies `mem` for particular types. After that Lean finds "
       "the instance by itself whenever it meets `∈` between terms of those types, and nothing more "
       "has to be written. Mind the order: `mem` takes the collection first and the element second.")
b.code("""
instance : Membership Aim.ZFCSet Aim.ZFCSet where
  mem := fun A x => Mem x A
""")
b.p("Read: sets can be members of sets, and `x ∈ A` means `Mem x A`. Here `fun A x => Mem x A` is the "
    "function that takes `A` and `x` and returns `Mem x A`. The two letters change places because "
    "`mem` receives the collection first, while our `Mem` takes the element first.")

b.h(2, "A first check")
b.p("An example confirms that the connection works: Lean now accepts `a ∈ A` as a statement about "
    "two sets.")
b.code("""
example (a A : Aim.ZFCSet) (h : a ∈ A) : a ∈ A := by
  exact h
""")
b.note("Examples",
       "An `example` is a theorem without a name. Lean checks it and then forgets it, so nothing "
       "later can use it. It is the way to test that Lean accepts something.")
b.p("Read: let `a` and `A` be sets, and suppose `a ∈ A`. Then `a ∈ A`. The mathematics is empty on "
    "purpose. What the example shows is that `∈` now has a meaning for sets.")

b.h(2, "The file so far")
b.p("The code is in `Aim/SetTheory/Constructions/ZFCSet/ZFCSet.lean`. For now everything stays "
    "together in that one file. It will be divided among several files later.")
b.code("""
namespace Aim

axiom ZFCSet : Type

namespace ZFCSet

  axiom Mem (x A : Aim.ZFCSet) : Prop

  instance : Membership Aim.ZFCSet Aim.ZFCSet where
    mem := fun A x => Mem x A

  example (a A : Aim.ZFCSet) (h : a ∈ A) : a ∈ A := by
    exact h

end ZFCSet

end Aim
""")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)

# every code line shown must be in StartingOut.lean (indentation aside)
src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in io.open(os.path.join(here, "StartingOut.lean"), encoding="utf-8").read().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S) + re.findall(r'b\.code\("([^"\n]+)"\)', src)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
print("code lines not in StartingOut.lean:", missing)
