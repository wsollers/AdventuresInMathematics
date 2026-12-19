# -*- coding: utf-8 -*-
"""The part "Lean Format: Axiom, Definition, Theorem" of "Set Theory Notes".
Every Lean line is in LeanFormat.lean beside this file, which compiles.
Run:  python add_lean_format.py <index of the final newline>
"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
from docgen import Builder, dump

b = Builder(int(sys.argv[1]))

b.h(1, "Lean Format: Axiom, Definition, Theorem")
b.p("This part shows how an axiom, a definition and a theorem are written in Lean. The examples are "
    "about a made-up type `Coin` and a made-up relation `heavier`. They are not set theory. Only the "
    "shape matters.")

b.h(2, "The common shape")
b.p("Every declaration has the same parts, in the same order:")
b.code("keyword name (givens) : statement := body")
b.p("The parts are these.")
b.table(["Part", "What it is", "Example"],
        [["keyword", "The kind of declaration.", "`axiom`, `def`, `theorem`"],
         ["name", "What later lines call it.", "`heavier_trans`"],
         ["givens", "What the statement is about. Each one is written `(name : type)`.", "`(a b : Coin)`"],
         ["`:` statement", "What is claimed, or the type of the thing being defined.", "`¬ heavier b a`"],
         ["`:=` body", "The value of a definition, or the proof of a theorem.", "`by` and the lines under it"]],
        [90, 228, 150])
b.p("The three keywords differ in what stands after `:=`.")
b.table(["Keyword", "After `:=`", "What Lean does"],
        [["`axiom`", "Nothing. An axiom has no `:=`.", "Accepts the statement without a proof."],
         ["`def`", "A value.", "Lets the name stand for that value."],
         ["`theorem`", "A proof.", "Checks the proof, then accepts the statement."]],
        [80, 170, 218])

b.h(2, "Axiom")
b.p("An axiom is accepted without proof, so it stops after the statement. An axiom can bring in a new "
    "thing as well as a fact. Below, the first two lines bring in a type and a relation. The last two "
    "state facts about them.")
b.code("""
axiom Coin : Type

axiom heavier : Coin → Coin → Prop

axiom heavier_irrefl : ∀ a : Coin, ¬ heavier a a

axiom heavier_trans :
  ∀ a b c : Coin, heavier a b → heavier b c → heavier a c
""")
b.p("Read each line like this.")
b.table(["Lean", "In English"],
        [["`axiom Coin : Type`", "There is a type called `Coin`. Its members are the coins."],
         ["`axiom heavier : Coin → Coin → Prop`",
          "For coins `a` and `b`, `heavier a b` is a statement. It may be true or false."],
         ["`heavier_irrefl`", "No coin is heavier than itself."],
         ["`heavier_trans`",
          "If `a` is heavier than `b`, and `b` is heavier than `c`, then `a` is heavier than `c`."]],
        [215, 253])
b.p("An arrow between statements reads “if … then”. A chain `P → Q → R` reads “if `P` and `Q`, then "
    "`R`”. The symbols `∀ a : Coin,` read “for every coin `a`”, and `¬` reads “not”.")

b.h(2, "Definition")
b.p("A definition gives a name to something built from what is already there. The value stands after "
    "`:=`. Here the type after the colon is `Prop`, so the thing defined is a statement about `a`.")
b.code("""
def IsHeaviest (a : Coin) : Prop :=
  ∀ b : Coin, ¬ heavier b a
""")
b.p("In English: a coin `a` is a heaviest coin when no coin `b` is heavier than `a`.")
b.p("A definition assumes nothing new. Wherever `IsHeaviest a` appears, it can be replaced by its "
    "right side. The tactic `unfold IsHeaviest` does that.")

b.h(2, "Theorem")
b.p("A theorem is a statement together with a proof. The givens before the colon are the objects and "
    "the hypotheses. The statement after the colon is the conclusion. The proof stands after `:=`, and "
    "`by` opens it.")
b.code("""
theorem heavier_asymm (a b : Coin) (h : heavier a b) :
    ¬ heavier b a := by
  intro h'
  exact heavier_irrefl a (heavier_trans a b a h h')
""")
b.p("The pieces are these.")
b.table(["Piece", "Role"],
        [["`theorem heavier_asymm`", "The keyword and the name."],
         ["`(a b : Coin)`", "The objects: two coins."],
         ["`(h : heavier a b)`", "A hypothesis, named `h` so that the proof can use it."],
         ["`¬ heavier b a`", "The conclusion."],
         ["`by` and the two lines under it", "The proof."]],
        [190, 278])
b.p("In English: let `a` and `b` be coins, and suppose `a` is heavier than `b`. Then `b` is not "
    "heavier than `a`.")
b.p("~~Proof.~~ Suppose `b` is heavier than `a`. By `heavier_trans`, `a` is heavier than `a`. This "
    "contradicts `heavier_irrefl`. □")
b.p("While a proof is unfinished, write `sorry` in its place. Lean accepts the file and warns that the "
    "proof is missing.")

b.h(2, "Axioms as the fields of a class")
b.p("The keyword `axiom` assumes its statement everywhere in the project. Our Lean project usually does "
    "something else: it lists the axioms as the fields of a class, the way `PeanoSystem` does. They "
    "are then assumed only by a theorem that asks for them. Each field has the same shape as before: "
    "a name, a colon and a statement.")
b.code("""
class Weighing (C : Type) where
  heavier : C → C → Prop
  irrefl : ∀ a : C, ¬ heavier a a
  trans : ∀ a b c : C, heavier a b → heavier b c → heavier a c

theorem asymm {C : Type} [Weighing C] (a b : C)
    (h : Weighing.heavier a b) : ¬ Weighing.heavier b a := by
  intro h'
  exact Weighing.irrefl a (Weighing.trans a b a h h')
""")
b.p("`[Weighing C]` reads “assume `C` satisfies the axioms of `Weighing`”. A field is used by its full "
    "name, such as `Weighing.trans`.")

ins, sty = b.requests()
here = os.path.dirname(os.path.abspath(__file__))
for name, reqs in (("batch-insert.json", ins), ("batch-style.json", sty)):
    io.open(os.path.join(OUT, name), "w", encoding="utf-8").write(dump(reqs))
    print(name, len(reqs), "requests", len(dump(reqs)), "chars")
print("end", b.end)
