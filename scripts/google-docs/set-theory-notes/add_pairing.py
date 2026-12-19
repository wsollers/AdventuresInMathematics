# -*- coding: utf-8 -*-
"""The part "The Pairing Axiom and the Pair {A, B}" of "Set Theory Notes".
Every Lean line is in Pairing.lean beside this file.
Run:  python add_pairing.py <index of the document's final newline>
      (the last paragraph of the document must be empty)
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

b.h(1, "The Pairing Axiom and the Pair {A, B}")
b.p("The third axiom is pairing. Two things appear with it for the first time. One is a step that is "
    "invisible on paper: going from “there exists a set such that …” to a name for that set. The other "
    "is a fault in the earlier lines of the file, which stayed hidden until this axiom was used. The "
    "repair comes first, because the code of this part depends on it.")

b.h(2, "First, a repair: one universe of sets")
b.p("The type of sets was first declared in `Type u`, with the level `u` left open. That gave one "
    "type of sets at each level. Membership was then declared for two sets of type `ZFCSet` with no "
    "level written, and where no level is written Lean gives each occurrence of `ZFCSet` a level of "
    "its own. So `Mem` became a relation between a set at one level and a set at a possibly "
    "different level, and every axiom stated with `∈` inherited the two levels.")
b.p("Nothing complained until the pairing axiom was used in a proof. The axiom says “there exists a "
    "set C”, and Lean could not work out at which level C lives. It stopped with the error “failed to "
    "infer universe levels”. There are two repairs. One writes the level at every use, as "
    "`ZFCSet.{u}`, so that both sides of `∈` are the same type. The other gives the sets a single "
    "universe. The file now uses the second: ZFC has one universe of sets, and one type is enough.")
b.code("axiom ZFCSet : Type")
b.p("This line replaces the one first written, and “Starting Out” above now shows it. With one type "
    "of sets, membership relates two sets of the same type, and no level has to be written anywhere.")

b.h(2, "The axiom of pairing")
b.p("Given two sets, there is a set whose members are exactly those two.")
b.box("Axiom", "3 — Pairing",
      "Let A and B be sets. Then there exists a set C such that, for every set x, x ∈ C if and only "
      "if x = A or x = B.\n"
      "∀A ∀B ∃C ∀x (x ∈ C ↔ x = A ∨ x = B)")
b.p("(Enderton, p. 18.) The word “exactly” has two halves, and “if and only if” carries both. From "
    "left to right: every member of C is A or is B, so C has no other members. From right to left: A "
    "and B are members of C. The first half alone would not be enough. It is true of the empty set as "
    "well.")
b.p("In Lean the axiom has the same shape.")
b.code("""
axiom Pairing (A B : ZFCSet) :
    (∃ C : ZFCSet, ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B)
""")
b.p("Read: for sets A and B, there exists a set C such that every set x is a member of C exactly when "
    "x = A or x = B. `∃ C : ZFCSet,` is “there exists a set C such that”, and `∨` is “or”.")

b.h(2, "The invisible step: from “there exists” to a name")
b.p("On paper the next sentence is “call this set {A, B}”, and nobody stops at it. Enderton does stop. "
    "A symbol may be introduced only when there is an object for it to name and no second object that "
    "it could name as well (p. 19). For the pair, the axiom gives existence and extensionality gives "
    "uniqueness: two sets that both have exactly the members A and B have the same members.")
b.p("Lean makes the step visible. `Pairing A B` is a proof that a set exists. It is not a set. Inside "
    "a proof, a proof of existence can be opened to get a witness. A definition cannot do that: Lean "
    "allows “there exists” to be opened only on the way to another statement. To define a set from "
    "the axiom we need a rule that hands over a witness, and Lean has one.")
b.note("Classical.choose",
       "Given a proof `h` of `∃ x, P x`, the term `Classical.choose h` is some `x` for which `P x` "
       "holds, and `Classical.choose_spec h` is the proof that it does. The first gives the object "
       "and the second gives its property, and Lean keeps the two apart. Both rest on "
       "`Classical.choice`, an axiom of Lean's own logic. The chosen object cannot be computed, so a "
       "definition that uses it is marked `noncomputable` (see the Lean note on that word).")
b.code("""
noncomputable def ZFCSet.pair (A B : ZFCSet) : ZFCSet :=
  Classical.choose (Pairing A B)
""")
b.p("Read: for sets A and B, `ZFCSet.pair A B` is the set that `Classical.choose` picks from the proof "
    "`Pairing A B`. The name is written with its prefix, so the definition lands in the namespace "
    "`ZFCSet` although the file has already closed that namespace.")
b.p("Which set does it pick? We cannot say, and it does not matter. By extensionality only one set "
    "has the property, so every choice gives the same set.")
b.p("**Two kinds of choice.** `Classical.choice` belongs to Lean's logic and picks a member of a Lean "
    "type. It is not the axiom of choice of ZFC, which is a statement about sets and comes much later "
    "(axiom 10 in the file). Compare the empty set. There the file declared the set itself by an "
    "axiom, with its property as a second axiom, and no choosing was needed. For pairs the file keeps "
    "the axiom in Enderton's form, “there exists”, and pays for the name with `Classical.choose`.")

b.h(2, "The notation {A, B}")
b.p("The symbols `∈` and `∅` were connected through classes. Lean's own braces are built from classes "
    "as well, `Singleton` and `Insert`: Lean reads `{a, b}` as “insert a into {b}”. Inserting a member "
    "into a set needs the union of two sets, which the file does not have yet. So for now the "
    "notation is declared directly.")
b.code("""
local notation "{" A ", " B "}" => ZFCSet.pair A B
""")
b.note("Notation",
       "The command `notation` adds new syntax and says what it stands for. Here `{A, B}` stands for "
       "`ZFCSet.pair A B`. The word `local` keeps the new syntax from leaving this file. It stands "
       "beside Lean's own braces, so Lean now has two readings of `{A, B}` and settles on the one "
       "that fits the types. Where it needs help, write the type: `({A, B} : ZFCSet)`.")

b.h(2, "The membership rule")
b.p("`{A, B}` is now a set, and so far nothing is known about it. `Classical.choose` hands over the "
    "set without its property. On paper the name and the property travel together: “the set whose "
    "members are A and B” says both at once. In Lean the property has to be fetched, once, with "
    "`Classical.choose_spec`, and stated as a theorem.")
b.code("""
@[simp]
theorem mem_pair (x A B : ZFCSet) :
    x ∈ {A, B} ↔ x = A ∨ x = B := by
  exact Classical.choose_spec (Pairing A B) x
""")
b.note("The simp attribute",
       "`@[simp]` in front of a theorem registers it with the tactic `simp` as a rewriting rule. "
       "From then on `simp` replaces `x ∈ {A, B}` by `x = A ∨ x = B` wherever it meets it. The "
       "attribute is a convenience. The theorem can be used by name without it.")
b.p("Read: let x, A and B be sets. Then x ∈ {A, B} if and only if x = A or x = B. The proof is one "
    "step. `Classical.choose_spec (Pairing A B)` is the proof that the chosen set satisfies the "
    "condition of the axiom for every x, and giving it `x` yields the statement for this x. Lean "
    "accepts it because `{A, B}` is, by definition, the chosen set.")
b.p("**Is this a limitation of Lean?** It is a difference in bookkeeping. Paper lets a name carry its "
    "property silently. Lean asks for the property to be written down once. After that the definition "
    "of the pair is never opened again: every later proof about pairs cites `mem_pair`, and none looks "
    "at `Classical.choose`.")

b.h(2, "An example")
b.p("The example states the membership rule once more and proves it from the theorem.")
b.code("""
example (x A B : ZFCSet) :
    x ∈ ({A, B} : ZFCSet) ↔ x = A ∨ x = B := by
  -- Given A, B make Pair
  have hpair := Pairing A B
  exact mem_pair x A B
""")
b.p("In English: let x, A and B be sets. Then x ∈ {A, B} if and only if x = A or x = B.")
b.p("In the Lean proof, the line beginning `have` puts the axiom for these A and B into the context "
    "under the name `hpair`. It shows where the pair comes from: `hpair` says that such a set exists, "
    "and `{A, B}` in the statement is the set chosen from it. The proof does not use `hpair` again. "
    "The last line finishes with `mem_pair`. The type written in `({A, B} : ZFCSet)` tells Lean which "
    "braces are meant.")

b.h(2, "Looking inside")
b.p("The file ends, for now, with lines that ask Lean to report on what has been declared. They prove "
    "nothing and can be deleted at any time. Three of them are shown here.")
b.code("""
set_option pp.universes true

#check ZFCSet.Mem
#check Pairing
#print axioms ZFCSet.pair
""")
b.note("Inspection commands",
       "`#check` prints the statement or the type of a name. `#print axioms` lists every axiom that a "
       "definition or a theorem depends on. `set_option pp.universes true` makes Lean print universe "
       "levels, which it normally hides. None of these changes what the file declares.")
b.p("With the first declaration, `#check ZFCSet.Mem` printed two different levels for its two sets. "
    "Now it prints none, because there is one type of sets. `#print axioms ZFCSet.pair` reports four axioms: `ZFCSet`, `ZFCSet.Mem` and "
    "`Pairing`, which are ours, and `Classical.choice`, which is Lean's and comes in through "
    "`Classical.choose`.")

b.h(2, "The file so far")
b.p("These lines follow the two examples about the empty set.")
b.code("""
axiom Pairing (A B : ZFCSet) :
    (∃ C : ZFCSet, ∀ x : ZFCSet, x ∈ C ↔ x = A ∨ x = B)

noncomputable def ZFCSet.pair (A B : ZFCSet) : ZFCSet :=
  Classical.choose (Pairing A B)

local notation "{" A ", " B "}" => ZFCSet.pair A B

@[simp]
theorem mem_pair (x A B : ZFCSet) :
    x ∈ {A, B} ↔ x = A ∨ x = B := by
  exact Classical.choose_spec (Pairing A B) x

example (x A B : ZFCSet) :
    x ∈ ({A, B} : ZFCSet) ↔ x = A ∨ x = B := by
  -- Given A, B make Pair
  have hpair := Pairing A B
  exact mem_pair x A B
""")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)

# every code line shown must be in Pairing.lean (indentation aside)
src = io.open(os.path.abspath(__file__), encoding="utf-8").read()
lean = [l.strip() for l in io.open(os.path.join(here, "Pairing.lean"), encoding="utf-8").read().split("\n")]
shown = re.findall(r'b\.code\("""\n(.*?)\n"""\)', src, re.S) + re.findall(r'b\.code\("([^"\n]+)"\)', src)
missing = [l for blk in shown for l in blk.split("\n") if l.strip() and l.strip() not in lean]
print("code lines not in Pairing.lean:", missing)
