# The move library: moves anchored to the algebra ladder

**A draft for review, written 15 December 2026.** Step 2 of its order of
work is done (see "Done: step 2") and point 6 of "Open" is decided.
Nothing else in it is decided. Backlog item:
[ALG-006](../TODO.md#alg-006--the-move-library-anchored-to-the-ladder).

It builds on three earlier notes and repeats none of them:

- [algebra-laws-rungs-certificates.md](algebra-laws-rungs-certificates.md):
  the laws, the rungs, the filing rule. The ladder used below is that one.
- [algebra-moves-and-certificates.md](algebra-moves-and-certificates.md),
  Parts 2, 2b and 2c: what a move is, the moves seen in his proofs and in
  the books, and the vocabulary of single steps.
- [arithmetic-structure-ladder.md](arithmetic-structure-ladder.md),
  section 6: fine moves and derived moves.

What is new here: each move is tied to the rung that carries it; each move
has a hypothesis form and a goal form, and the two can need different
rungs; each tactic is traced to the lemmas it cites; and the state of
every lemma was read from Lean today.

## Asked for

The user, 15 December 2026, after proving in `Subtraction.lean` with the
left and right lemmas by hand: "stop worrying about left cancel, right
cancel, Have a Cancellative that is both ... it's like we are programming
in assembly, when we should be programming in a higher level langauge."

And of this draft: "look carefully at the Semigroups and magma and monoids
etc that the pasted in belongs. I will take some meta programming, but I
would like it to be anchored in proper algebra I can see and trace. If we
have a set of lemmas we have to prove to build this library that is ok,
that will be an accelerant. like the tactic we write/rewrite (and we have
some) should be traceable to these rules. LAter there will be things in
algebra we deal with that don't have these properties, but that's ok".

**The pasted text.** A conversation he had with another assistant:
Birkhoff's five rules, the completeness theorem, a "library of acceptable
moves", and a table of the classes that carry each move. It is used here
as a reading list and a checklist. No decision is taken from it. Where it
is wrong for this project, the section "Corrections" says so.

## The large step

Written 15 December 2026, after the build list below. The user on that
list: "That is a lot of stuff. I was thinking like this", with two
examples:

```lean
have hans := add_expressions ≤ hab hcd   -- hab : a ≤ b, hcd : c ≤ d
have hans := add_expressions = hab hcd   -- hab : a + b = e, hcd : c + d = f
```

and: "for the large algebraic step where the operator passed in and the
types had to agree that they supported the needed algebraic
requirements." Then, of the build list: "There are still the finer grain
algebraic ones like you have mentioned, but these would be like an
orchestrator of those with some solver."

So there are two levels, and the build list is not withdrawn:

| Level | What it is | Example |
|---|---|---|
| Fine | one law or one lemma at a time: the build list, and his named lemmas | `add_le_add_left hab c`, `rw [add_zero] at h` |
| Large | one step of algebra as written on paper; it picks the fine lemma, and a small solver tidies the result | `add_expressions hab hcd` |

**What a large step is made of.** Three parts, each traceable:

1. **A class that says the step is allowed.**
   `Compatible op r s t`: the operation `op` carries a fact `r a b` and a
   fact `s c d` to the fact `t (op a c) (op b d)`. The operation and the
   relations are arguments, as he asked. The carrier's algebra is what
   each instance asks for.
2. **One instance for each allowed case**, and each instance is one named
   lemma. Where no instance exists the step is refused.
3. **The move**, in two forms. As a term, `add_expressions hab hcd` (the
   relation is read from the two facts) or `add_expressions ≤ hab hcd`
   (the relation of the result is written, and Lean checks it). As a
   tactic, `add_expressions hab hcd` combines, then tidies and closes the
   goal.

**The instances for `+`.** All five lemmas are in the project and proved.

| First fact | Second fact | Result | Lemma | Asks for |
|---|---|---|---|---|
| `=` | `=` | `=` | congruence, for every operation | nothing |
| `≤` | `≤` | `≤` | `add_le_add` | `IsOrderedAddMonoid` |
| `<` | `<` | `<` | `add_lt_add` | the same |
| `≤` | `<` | `<` | `add_lt_add_of_le_of_lt` | the same |
| `<` | `≤` | `<` | `add_lt_add_of_lt_of_le` | the same |

**The solver.** After combining, the result often differs from the goal
only by grouping, order of summands, or a `0`. The tactic form tries, in
order: the result as it stands; the result after `x + 0` and `0 + x` are
removed; the result after regrouping and reordering the sums (Lean's
`ac_nf`, which reads the project's `IsAddAssoc` and `IsAddComm`). It
uses no order lemma, so it cannot hide the step itself.

**Tried in scratch against the project** (`AddExpressions2.lean`; it
compiles with no error, and his first example depends on no axioms):

- his first example exactly as typed;
- his second example, once `e f` are bound and the sum is grouped
  `a + b + (c + d)`, asking only `[Add X]`. As typed it has three faults
  of its own: `e` and `f` are not bound (the project has `autoImplicit`
  off), the last line `exact` has no term, and `a + b + c + d` means
  `((a + b) + c) + d`, which the term form does not regroup. The tactic
  form proves it as he grouped it, given `[IsAddAssoc X]`;
- `0 ≤ a → 0 ≤ b → 0 ≤ a + b` and `0 ≤ a → 0 < b → 0 < a + b` in one
  line each (today three lines in `Arithmetic/Addition/Signs.lean`);
- `a ≤ b → c ≤ d → c + a ≤ d + b`, the sum in the other order;
- three facts, by two steps.

**What is refused, and how it reads** (`AddExpressions.lean`):

- `add_expressions < hab hcd` with two `≤` facts: "failed to synthesize
  `Compatible (fun x y => x + y) LE.le LE.le LT.lt`".
- `multiply_expressions hab hcd` with two `≤` facts: "failed to
  synthesize `Compatible (fun x y => x * y) LE.le LE.le LE.le`". This is
  right: the product of two comparisons is false without signs. It is
  his "troubling" case. Multiplying two equations is allowed.

**The other large steps of the same shape** (table D below, "Two
statements into one"). Not prototyped:

| Step | Would cite | Why it is not a plain instance |
|---|---|---|
| `subtract_expressions` | `sub_le_sub : a ≤ b → c ≤ d → a - d ≤ b - c` | the second fact is used turned round |
| `multiply_expressions` on comparisons | `mul_le_mul : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d` | two sign conditions come back as goals |
| `negate_expression` | `neg_le_neg`, `neg_lt_neg` | one fact, the relation turned round |

**How it sits on the build list.** The large step needs none of the
build list to work for `+`: its five lemmas are already his. The build
list is the fine level under the one-fact steps (`add_both_sides` and
its fellows). The two meet in one place: a one-fact step is the two-fact
step with `c = c` as the second fact.

**Mathlib, looked up in the pinned copy on this day.** The same idea is
`Covariant M N μ r` and `CovariantClass`, with the operation `μ` and the
relation `r` as arguments. Its lemma names are the project's:
`add_le_add`, `add_lt_add`, `add_lt_add_of_le_of_lt`,
`add_lt_add_of_lt_of_le`. Its tactics for the step: `linarith` proves
the mixed case, `linear_combination h₁ + h₂` proves his second example,
and `gcongr` does not prove the mixed case (it asks for `a < b`). Mathlib
has no `Compatible`; that name and `add_expressions` are working names.

**Open on it.** The names; whether the term form, the tactic form or
both; whether it is built now. Nothing under `Aim/` is written.

## The move log: subtraction

Started 15 December 2026, at the user's word: "Lets try it on
Subtraction. I will tell you the moves i would make and we record and
dedupe." And his aim: "if we can have the algebra know the structure
and its bounded laws then we wont need specific structures."

On that aim. A move finds the laws through the type: it asks Lean for
the instance, and the instance is there because the type's structure
supplies it. So the structures stay, and they are what a move reads.
What goes is the lemma name tied to one structure, written by hand in
the proof.

**The file.** `Aim/Algebra/Arithmetic/Subtraction/Order.lean`
states 31 lemmas over `[AddCommGroup X] [LinearOrder X]
[IsOrderedAddMonoid X]`. All 31 are open: on this day the file was found
with every proof filled in by another session, and at his word ("can you
sorry them all") it was put back to the committed version, which
differed only in the proofs. They fall into eight shapes. One lemma of each shape is enough to ask about.

| Shape | Lemmas | The first of them |
|---|---|---|
| A. Sign of a difference | `sub_nonneg`, `sub_pos`, `sub_nonpos`, `sub_neg` | `0 ≤ a - b ↔ b ≤ a` |
| B. Subtract the same from both sides | `sub_le_sub_right`, `sub_lt_sub_right`, `sub_le_sub_iff_right`, `sub_lt_sub_iff_right` | `a ≤ b → a - c ≤ b - c` |
| C. Subtract both sides from the same | `sub_le_sub_left`, `sub_lt_sub_left`, `sub_le_sub_iff_left`, `sub_lt_sub_iff_left` | `a ≤ b → c - b ≤ c - a` |
| D. Two facts, crosswise | `sub_le_sub`, `sub_lt_sub` | `a ≤ b → c ≤ d → a - d ≤ b - c` |
| E. A term across | `le_sub_iff_add_le`, `sub_le_iff_le_add`, `lt_sub_iff_add_lt`, `sub_lt_iff_lt_add`, and the four with a prime | `a - c ≤ b ↔ a ≤ b + c` |
| F. Two differences | `sub_le_sub_iff` | `a - b ≤ c - d ↔ a + d ≤ c + b` |
| G. Subtract a nonnegative or a positive | `sub_le_self`, `sub_lt_self`, `sub_le_self_iff`, `sub_lt_self_iff` | `0 ≤ b → a - b ≤ a` |
| H. Exchange | `sub_le_comm`, `le_sub_comm`, `sub_lt_comm`, `lt_sub_comm` | `a - b ≤ c ↔ a - c ≤ b` |

**The log.** His moves, in his words, one row for each move of each
shape. Filled in as he gives them.

| Shape | Step | His move, in his words | Large move | Fine lemmas it would cite |
|---|---|---|---|---|
| A | `0 ≤ a - b` to `b ≤ a` | "combine_cancel hamb b" | add `b` to both sides, cancel `-b + b`, drop `0 +` | `add_le_add_left`; `sub_eq_add_neg`, `neg_add_cancel`, `zero_add`, `add_zero` |
| A | `b ≤ a` to `0 ≤ a - b` | "move_right hba b" | subtract `b` from both sides, cancel `b + -b` | `add_le_add_left` at `-b`; `add_neg_cancel` |
| B | `a < b` to `a - c < b - c` | `add_both_sides (-c) at h`, then `exact h` (his proof of `sub_lt_sub_right`) | subtract `c` from both sides; nothing to cancel | `add_lt_add_left` at `-c` |
| E | `b ≤ c - a` to `a + b ≤ c` | `add_both_sides (a) at hbca`, then `exact hbca` (his `le_sub_iff_add_le'`). The `exact` is refused: the move leaves `b + a ≤ c` | a term across, then close up to order | `add_le_add_left`; `add_comm` for the close |
| E | `a + b ≤ c` to `b ≤ c - a` | `add_both_sides (-a) at habc`, then `exact habc`. Compiles | a term across | `add_le_add_left` at `-a` |
| C | `a < b` to `c - b < c - a` | First: "This is one I would take my time on because it is not-trivial with the sign flip." Then his three steps: `add_both_sides (c) at h`, `subtract_both_sides a at h`, `subtract_both_sides b at h` | the same thing to both sides, three times: add `c`; take `a` across; take `b` across | `add_lt_add_left` three times; cancelling by `aim_ring` and `cancelOpposites`. No negation lemma |
| D | `c < d` to `-d < -c` | "multiply_inqequality_neg_one at hcd" ("because i mess up < >") | negate both sides; the comparison turns round | `neg_lt_neg`, which rests on the open `neg_le_neg`; or the first move twice (`subtract_both_sides c`, then `d`), which rests on nothing open |
| D | `a < b` and `-d < -c` to `a + -d < b + -c` | "add_inequalities hab hcd at hab", then `exact hab` | two facts into one, by `+` | `add_lt_add` (his, proved); `add_le_add` and the two mixed for the other cases |

On shape A he said: "sub_nonneg is a <-> so I know whatever i do to the
left or right end of one i can do the the other, that may be a bit
spicy. so i will construct." So he splits the `↔` and gives one move
for each leg.

Tried in scratch (`ShapeA.lean`, no error):

- Each of his two moves is a tactic the project has, under another
  name. `add_both_sides b at hamb` turns `0 ≤ a - b` into `b ≤ a`.
  `subtract_both_sides b at hba` turns `b ≤ a` into `0 ≤ a + -b`, and
  `exact hba` then closes `0 ≤ a - b`.
- His two names written as one-line macros over those two tactics, each
  closing the goal with the result. With them `sub_nonneg` compiles as
  he typed it, comment marks removed. So do `sub_pos`, `sub_nonpos` and
  `sub_neg`, with the same two lines.

His form differs from the existing one in two ways: the hypothesis comes
first and the term second (`move_right hba b` against
`subtract_both_sides b at hba`), and the move also closes the goal.

He then proved `sub_nonneg`, `sub_pos` and `sub_nonpos` himself with the
two existing tactics, each followed by `exact` (15 December 2026). The
pasted proofs compile; notes Q402.

**Deduped.** One row for each distinct large move, once the log has
rows.

| Large move | Shapes that use it | Exists today as |
|---|---|---|
| The same thing to both sides, then cancel and tidy. In A a term goes across; in B nothing cancels; in C it is used three times | A, both legs; B; C | `add_both_sides c at h`, `subtract_both_sides c at h` |
| Negate both sides; the comparison turns round. His name: `multiply_inqequality_neg_one at h` | D | `multiply_both_sides (-1) at h`, added 16 December 2026: `a ≤ b` becomes `-b ≤ -a` by his `neg_le_neg` or `neg_lt_neg`, with no `*` needed. Also `subtract_both_sides c at hcd` then `subtract_both_sides d at hcd` |
| Multiply both sides by a signed fraction. Asked for after subtraction: "we need a multiply (+/_)(p/q) for inequalities and or equations" | multiplication, to come | `multiply_both_sides c at h` with `c` such as `1 / 2`, `-3 / 4`, `-2`; the sign is proved by the new `aim_sign`, and a negative factor turns the comparison round |
| Two facts into one, by `+`. His name: `add_inequalities h₁ h₂ at h₁` | D | `add_inequalities h₁ h₂ at h`, added 16 December 2026 with `subtract_inequalities`, `add_equations` and `subtract_equations`, at his word. It tries `add_le_add`, `add_lt_add` and the two mixed lemmas in turn; no class is involved. Subtracting turns the second comparison round (`a - d ≤ b - c`, his range rule under "Kept examples"); for equations nothing turns round. The prototype `add_expressions` (section "The large step") stays a prototype |
| Close the goal with `h` when the two differ only in order and grouping. Asked for on shape E: "can we make the solver resolve commutative issues?" | E (`le_sub_iff_add_le'`, `sub_le_iff_le_add'`); C by the second way | `exact_comm h`, added to `Aim/Common/AimTactic.lean` on 15 December 2026 |
| Write `x + -y` as `x - y`, at all places or at a chosen one. Asked for by him after shape C: "I would then want one like nth rw to turn -?'s into - ?'s" | after any of the above, for reading; `exact` does not need it | `fold_sub` and `fold_sub at h`, added to `Aim/Common/AimTactic.lean` on 15 December 2026 at his word ("add fold_sub to AimTactic"); it does all places. `nth_rw 2 [← IsSubEqAddNeg.sub_eq_add_neg] at h` does the second only |

His two names are one move read in two directions. In the first leg the
subtracted `b` goes from the right side to the left; in the second the
`b` goes from the left side to the right. So `move_right` has a twin
`move_left`, and "combine_cancel hamb b" is `move_left hamb b`. Not
decided: one name with a direction, or his two names.

The move is reversible, which is his "spicy" remark: one reversible
move could prove both legs of the `↔` at once. No such form exists
today. Noted, not proposed.

**A suggestion, made before he has given any move, to be tested against
the log.** Asked: "What do you suggest for large scale algebra moves?"

| Large move | What it does | Today |
|---|---|---|
| Same thing to both sides | add or subtract `c` on both sides of `=`, `≤`, `<`; forward and back | `add_both_sides`, `subtract_both_sides` |
| A term across | a term changes side and changes sign | none; it is the move above, then cancel, then tidy |
| Negate both sides | the comparison turns round | none |
| Two facts into one | add, or subtract crosswise | `add_inequalities`, `subtract_inequalities`, `add_equations`, `subtract_equations` |
| Chain | two comparisons end to end | `aim_order` |
| Replace by an equal | one expression for another equal to it | `rewrite_expr old as new` |
| Tidy | regroup, drop `0`, `a - a = 0`, `a + -b` as `a - b` | `cancel_add` in part |

Guess: shapes A to H need the first four and the tidy, and no others.
After shape A: one of the four used, the first two rows being one move.
After shape B: still one. Five lemmas proved by him, one deduped move.
After shape C: still one, and the guess is wrong on one point. The turn
of the comparison did not need a move of its own: his three steps leave
`h : a + c < b + c`, then `h : c < b + (c + -a)`, then
`h : c + -b < c + -a`, and `exact h` closes `c - b < c - a`
(`ShapeC.lean`; axioms `[propext, Quot.sound]`, no `sorryAx`, so it
does not rest on the open `neg_le_neg`). "Negate both sides" would be a
shorter way to say it, not a needed one.

His own remark on shape C: "I could have even shorted it moe by doing 1
sub but I am more for understandable". Checked: one step,
`add_both_sides (c - a - b) at h`, leaves the same `h`, and so do two,
`add_both_sides c at h` then `subtract_both_sides (a + b) at h`
(`OneStep.lean`). He keeps the three.

After shape D: three moves, as the guess had it for this shape. Tried in
scratch (`ShapeD.lean`, no error): `sub_lt_sub` with today's tactics in
four lines; his two names as prototypes, with which his lemma compiles
as typed (the name's spelling corrected, the trailing `sorry` removed);
the `≤` twin `sub_le_sub` by the same three lines. The prototype of his
adding move needs no class: it tries his four lemmas in turn, as
`add_both_sides` does today. The prototype of the negating move rests on
two rules proved by the first move twice; they show no `sorryAx`. The
rule for `≤` has the statement of his open exercise `neg_le_neg`.

His second way for shape C, on `sub_le_sub_left` (15 December 2026):
"This isn't the way i'de prove. I would have multiplied the one by -a1
and then added. So i think they wanted me to do a bit different." That
is the textbook route and the order of the files (`Negation.lean` comes
first): `have hneg := neg_le_neg h`, then
`exact add_le_add_right hneg c`. It compiles and rests on the open
`neg_le_neg`; his three crossings rest on nothing open (`#laws`: 6 laws).
Both are entered: three crossings, or negate and add.

And on what he wants from the moves: "I am fine using regular things
just not the step by step." The step by step, for the same lemma, is
`RegularProof.lean`: his three moves written out as three
`add_lt_add_left` and eleven rewrites, 16 lines of proof against his 4.

**Kept examples.** Lemmas he has asked to keep as the model of a move.

| Lemma | The model of | His words | The proof in that form, today |
|---|---|---|---|
| `sub_le_sub : a ≤ b → c ≤ d → a - d ≤ b - c` | a sign flip, then an add | "This is an interesting one from order: sub_le_sub I don't want to lose it -wrt- a sign flip and add" (15 December 2026) | `have hneg := neg_le_neg hcd` (gives `-d ≤ -c`), `have hadd := add_le_add hab hneg` (gives `a + -d ≤ b + -c`), `exact hadd` |

Checked (`ShapeD2.lean`): that form compiles and rests on 7 laws, with
`neg_le_neg` open under it. With the flip done by two crossings
(`subtract_both_sides c at hcd`, `subtract_both_sides d at hcd`) in
place of `neg_le_neg`, the same 7 laws and nothing open. When the two
moves of shape D are built, this lemma is their first test:
`multiply_inequality_neg_one at hcd`, `add_inequalities hab hcd at hab`,
`exact hab`.

His reading of it, the same day: "It is more like a range op. more for
an interval or abs value". Read that way the three lemmas are the
arithmetic of ranges, with `x` between `a` and `b` and `y` between `c`
and `d`:

| Range rule | Lemma | Shape D step |
|---|---|---|
| `x + y` lies between `a + c` and `b + d` | `add_le_add` | the add |
| `-y` lies between `-d` and `-c` | `neg_le_neg` | the sign flip |
| `x - y` lies between `a - d` and `b - c` | `sub_le_sub` | the flip, then the add |

So `sub_le_sub` is used where a difference has to be bounded from two
bounds, which is the work of intervals and of absolute value, and less
the work of rearranging one comparison. It is a two-fact step, not a
move on one fact.

### Are the laws enforced?

Asked 15 December 2026: "Are we enforcing the proper algebra. IE
requiring left right orperations as needed or assoc etc..."

**Enforced, by Lean.** A move can only apply a lemma, and each lemma
names the laws it needs as instances. Tried on types that lack a law
(`MissingLaw.lean`):

| The type has | The step | What happens |
|---|---|---|
| `[Add X]` only | `add_both_sides c at h` on `a = b` | `a + c = b + c`; right, no law is needed |
| `[AddGroup X]`, not commutative | `add_both_sides b at h` on `a - b = 0` | `a = b`; right, this needs no commutativity |
| `[AddGroup X]`, not commutative | `subtract_both_sides b at h` on `b + a = c` | `b + (a + -b) = c + -b`, left as it is; right, it is not `a` there |
| `[AddCommGroup X]` | the same | `a = c + -b` |
| an order with no `IsOrderedAddMonoid` | `add_both_sides c at h` on `a ≤ b` | the move fails. The message is poor: "Function expected at h" |

**The laws each of his proofs used** (first computed in scratch; the
command is now `#laws name` in `Aim/Common/AimTactic.lean`, added 15
December 2026 at his word, with `tests/Laws.lean`. It also names the
open proofs under a lemma):

| Lemma | Laws |
|---|---|
| `sub_nonneg`, `sub_nonpos` | 8: `add_assoc`, `add_comm`, `add_zero`, `zero_add`, `add_neg_cancel`, `neg_add_cancel`, `sub_eq_add_neg`, and of the order only `IsOrderedAddMonoid.add_le_add_left` |
| `sub_pos`, `sub_neg` | 14: those 8, and `add_left_cancel`, `le_of_add_le_add_left`, `le_refl`, `le_antisymm`, `le_total`, `lt_iff_le_not_le` |
| `sub_lt_sub_right` | 12: the 14 less `neg_add_cancel` and `sub_eq_add_neg` |

**Not enforced, or not seen.**

1. The laws are not shown. A move uses `add_comm` and `add_assoc` in its
   tidy without saying so. The table above had to be computed.
2. Left and right are not kept apart. The tidy brings a term to its
   negative by `add_comm`, so one move serves both sides. In a
   commutative structure that is correct. In one that is not, the move
   stops, as the third row shows; it does not fall back to the law of
   one side.
3. The statement asks for the whole rung, and the proof uses less.
   `sub_nonneg` asks for `[LinearOrder X]` and uses no law of the order
   but `add_le_add_left`: no totality, not even transitivity. The cause
   is in the fine lemmas, which are each stated at the full rung.
4. The strict lemmas use `le_total`. That comes from how
   `add_lt_add_left` is proved today, not from the mathematics.
5. `add_both_sides c` adds on the right only. Found on shape C, his
   second way: after `have hneg := neg_le_neg h`, `add_both_sides c at
   hneg` gives `-b + c ≤ -a + c`, and `exact` refuses it for
   `c - b ≤ c - a`. The lemma that adds on the left,
   `add_le_add_right hneg c`, gives `c + -b ≤ c + -a`, which `exact`
   takes. So there is a left and a right here, and the move offers one.
   (`add_both_sides` also left `0 + x` behind in a file that imports no
   `Rules.lean`, such as `Negation.lean`, where the rule set `aim_ring`
   is empty. At his word, 16 December 2026, it now cites
   `IsZeroAdd.zero_add` and `IsAddZero.add_zero` itself before it
   returns. The same day it was given `IsSubEqAddNeg.sub_eq_add_neg`
   and `neg_neg` too: without them `a - c + b + c` did not cancel,
   because the cancelling looks for `-c` and `a - c` hides it.)
   Met again on shape E, and answered there with `exact_comm h`, which
   closes the goal up to the order and grouping of sums and products,
   by the type's own commutative and associative laws.

## The build list

Written 15 December 2026, at the user's word: "I think we should list
exactly the indented list of what we want to build so it is clear."
His idea, in his words: "Currying the op and passing in input should be
able to work for most well behaved things (numbers), even across order
ops ... and we can avoid the troubling */ ops that might flip the sign
/ tho flip sign would be a good one as well. as well as a few special
equational, implicational, or expressional ones."

**The idea in one line.** Fix one argument of an operation and it is a
function of one variable: `(· + c)`, `(c * ·)`, `(- ·)`. A move is
"apply this function to both sides". What the move does to `=`, `≤` and
`<` is decided by four properties of the function, and by nothing else:

| The function is | Then on both sides it | Undoing it |
|---|---|---|
| any function | keeps `=` (this is congruence, no algebra) | |
| `Injective` | | gives back `=`: `f a = f b ↔ a = b` |
| `Monotone` | keeps `≤` | |
| `StrictMono` | keeps `<` | gives back `<` and `≤` |
| `Antitone` | turns `≤` round | |
| `StrictAnti` | turns `<` round | gives back `<` and `≤`, turned round |

So there is one move and a short table of facts, one line per curried
operation, in place of one lemma for each operation, relation and side.

Tried in scratch against the project (`Curried.lean`): the definitions,
the general theorem `StrictMono.lt_iff_lt`, the facts for `(· + c)` and
`(- ·)`, one tactic that applies a function to both sides of `=`, `≤`
and `<` and turns the relation round for negation, and the lemma
`add_lt_add_iff_right` in one line from the general theorem. It compiles.

Marks: **have** is in the project today; **new** is to be written;
(M) the name is Mathlib's, looked up in the pinned Mathlib on this day;
(P) Mathlib has no such name and the name is by the project's rule.

### The list

- **1. Definitions: what can be said of a function or an operation**
  - **1.1 Of one function `f : X → Y`**
    - `Injective f`: `f a = f b → a = b`. new (M)
    - `Involutive f`: `f (f a) = a`. new (M)
    - `Monotone f`: `a ≤ b → f a ≤ f b`. have
    - `Antitone f`: `a ≤ b → f b ≤ f a`. have
    - `StrictMono f`: `a < b → f a < f b`. new (M)
    - `StrictAnti f`: `a < b → f b < f a`. new (M)
  - **1.2 Of one operation `op`**
    - `Associative`, `Commutative`. have
    - `IsLeftIdentity e`, `IsRightIdentity e`, `IsIdentity e`, `HasIdentity`. have
    - `IsLeftAbsorbing z`, `IsRightAbsorbing z`, `IsAbsorbing z`. have
    - `Idempotent`: `op a a = a`. new
    - `IsLeftInverseOperation e inv`: `op (inv a) a = e`. new
    - `IsRightInverseOperation e inv`: `op a (inv a) = e`. new
    - `IsInverseOperation e inv`: both. new
    - `IsLeftCancellable a`: `op a b = op a c → b = c`. new
    - `IsRightCancellable a`: `op b a = op c a → b = c`. new
    - `IsCancellable a`: both. new
    - `LeftCancellative`, `RightCancellative`: every `a` is. new
    - `Cancellative`: both. new
  - **1.3 Of two operations**
    - `LeftDistributiveOver`, `RightDistributiveOver`, `DistributiveOver`. have
    - `Absorbs`: `op₁ a (op₂ a b) = a`. new
  - **1.4 Of a function and an operation**
    - `f.DistributesOver op`: `f (op a b) = op (f a) (f b)`. new
    - `f.Exchanges op₁ op₂`: `f (op₁ a b) = op₂ (f a) (f b)`. new
- **2. Theorems proved once**
  - **2.1 Undoing a function on both sides**
    - `Injective.eq_iff`: `f a = f b ↔ a = b`. new (M)
    - `Injective.ne`: `a ≠ b → f a ≠ f b`. new (M)
    - `Involutive.injective`. new (M)
    - `StrictMono.lt_iff_lt`: `f a < f b ↔ a < b`. new (M)
    - `StrictMono.le_iff_le`: `f a ≤ f b ↔ a ≤ b`. new (M)
    - `StrictAnti.lt_iff_gt`: `f a < f b ↔ b < a`. new (M)
    - `StrictAnti.le_iff_ge`: `f a ≤ f b ↔ b ≤ a`. new (M)
    - `StrictMono.injective`, `StrictAnti.injective`. new (M)
    - `StrictMono.monotone`, `StrictAnti.antitone`. new (M)
  - **2.2 About one operation**
    - An identity is unique; an absorbing element is unique. have
    - One side from the other under commutativity: identity, distributivity. have
    - The same for inverse and for cancellation. new
    - A left inverse and a right inverse of one element are equal. new
    - Inverses give cancellation, left and right. new
    - The inverse operation is involutive. new
    - The inverse of the identity is the identity. new
    - `inv (op a b) = op (inv b) (inv a)`. new
    - `op.LeftCancellative ↔ ∀ a, Injective (op a)`, and on the right. new.
      This is the join between 1.2 and 1.1: cancelling is undoing the
      curried operation.
    - Two operations that absorb each other are idempotent. new
- **3. Each class is a general law** (one `_iff` theorem each)
  - The 12 classes for associativity, commutativity, identity, absorbing
    element, distributivity. have
  - `IsAddNegCancel`, `IsNegAddCancel`: inverse operation of `+`. new
  - `IsMulInv`, `IsInvMul`: inverse operation of `*`. new
  - `IsAddLeftCancel`, `IsAddRightCancel`: cancellation of `+`. new
- **4. Facts: one line for each curried operation**
  - **4.1 Stage 1: addition and the sign. No condition on `c`.**
    - `add_left_injective c`: `Injective (· + c)`. new (M)
    - `add_right_injective c`: `Injective (c + ·)`. new (M)
    - `add_left_mono c`: `Monotone (· + c)`. new (M)
    - `add_right_mono c`: `Monotone (c + ·)`. new (M)
    - `add_left_strictMono c`: `StrictMono (· + c)`. new (M)
    - `add_right_strictMono c`: `StrictMono (c + ·)`. new (M)
    - `neg_involutive`: `Involutive (- ·)`. new (M)
    - `neg_injective`: `Injective (- ·)`. new (M)
    - `neg_antitone`: `Antitone (- ·)`. new (P)
    - `neg_strictAnti`: `StrictAnti (- ·)`. new (P)
    - Subtraction needs no facts: `a - c` is `a + -c` by definition.
  - **4.2 Stage 2: multiplication. Every fact has a condition on `c`.**
    - `mul_left_injective₀`: `c ≠ 0 → Injective (· * c)`. new (M)
    - `mul_right_injective₀`: `c ≠ 0 → Injective (c * ·)`. new (M)
    - `strictMono_mul_right_of_pos`: `0 < c → StrictMono (· * c)`. new (M)
    - `strictMono_mul_left_of_pos`: `0 < c → StrictMono (c * ·)`. new (M)
    - `monotone_mul_right_of_nonneg`: `0 ≤ c → Monotone (· * c)`. new (M)
    - `monotone_mul_left_of_nonneg`: `0 ≤ c → Monotone (c * ·)`. new (M)
    - `strictAnti_mul_right`: `c < 0 → StrictAnti (· * c)`. new (M)
    - `strictAnti_mul_left`: `c < 0 → StrictAnti (c * ·)`. new (M)
    - `antitone_mul_right`: `c ≤ 0 → Antitone (· * c)`. new (M)
    - `antitone_mul_left`: `c ≤ 0 → Antitone (c * ·)`. new (M)
    - Division needs no facts: `a / c` is `a * c⁻¹` by definition.
  - **4.3 Stage 3: the inverse**
    - `inv_involutive`, `inv_injective`. new (M)
    - `x⁻¹` turns the order round on the positive elements only. This
      needs the forms on a subset (`StrictAntiOn`) and is last.
- **5. The named lemmas, each one line from 2 and 4** (the names proofs cite)
  - On `+`: `add_left_inj`, `add_right_inj`, `add_le_add_iff_left`,
    `add_le_add_iff_right`, `add_lt_add_iff_left`, `add_lt_add_iff_right`.
  - On the sign: `neg_neg`, `neg_inj`, `neg_le_neg_iff`, `neg_lt_neg_iff`.
  - On `*`, stage 2: `mul_left_inj'`, `mul_right_inj'`, and the `↔`
    lemmas for a positive and for a negative factor.
  - These are stated today; several are his open exercises and several
    are the copies of "Open", point 6.
- **6. The moves** (tactics, in `Aim/Common/AimTactic.lean`)
  - `apply_both_sides f at h`: new. Reads the relation of `h`, finds the
    fact about `f` in the table of part 4, and replaces `h`. For an
    antitone `f` the relation comes out turned round. A condition on `c`
    is taken from the hypotheses.
  - `apply_both_sides f`: new. The goal form: to prove `a < b`, prove
    `f a < f b`. Uses the "undoing" theorems of 2.1.
  - `cancel_both_sides f at h`, `cancel_both_sides f`: new. From
    `f a < f b` to `a < b`, on a hypothesis or the goal.
  - `negate_both_sides at h`: new. The sign flip: `apply_both_sides (- ·)`.
  - `add_both_sides c at h`, `subtract_both_sides c at h`: have. They
    become `apply_both_sides (· + c)` and `(· + -c)`, then the tidy step.
  - `multiply_both_sides c at h`, `divide_both_sides c at h`: have.
    Stage 2: they become `apply_both_sides (· * c)` and `(· * c⁻¹)`.
  - A table of facts the tactic reads (an attribute), so a new fact adds
    a new case with no change to the tactic. `help?` reads the same table.
- **7. The special moves** (not a function on both sides)
  - Equational, inside one side: `rewrite_expr old as new`, `cancel_add`,
    `cancel_mul`, `expand_products`, `factor_common`. have.
  - Equational, to name with him: regroup a sum (his question "how do i
    regroup"); fold `a + -b` back to `a - b` (his question on `-b + a`).
  - Implicational: a chain of comparisons, `aim_order`. have. The zero
    product (`a * b = 0`) is stage 2.
  - Expressional: `aim_abs` for absolute values. have.

### Not on the list

- A class indexed by the operation (`IsCommutativeOp op`) and a tactic
  that takes the operation (`comm_op (· + ·)`), as in the pasted text.
  Compiled and found to be longer to use than `add_comm`.
- Any change to the classes or to the names proofs cite.
- The moves across a comparison (`a - c ≤ b` to `a ≤ b + c`). They are
  two steps of this list: apply `(· + c)`, tidy. Whether they keep names
  of their own is "Open", point 1.

### Counts and who writes

| Part | New | Proposed writer |
|---|---:|---|
| 1. Definitions | 17 | Claude, on his word, as on 8 December 2026 |
| 2. Theorems proved once | about 23 | Claude, with every proof, on his word |
| 3. Bridges | 6 | Claude |
| 4. Facts, stage 1 | 10 | Claude; each is one line from a law or a lemma |
| 4. Facts, stages 2 and 3 | 12 | later |
| 5. Named lemmas | none new | his; each becomes one line |
| 6. Moves | 4 tactics and the table | Claude |

The proposed writer is a proposal. Parts 1 to 4 are not his exercises
today because none of them is stated.

**The trap in Mathlib's names.** `add_left_strictMono` is about
`fun x => x + c`: the *variable* is on the left. `add_right_injective c`
is about `fun x => c + x`. The list above writes the function out each
time for that reason.

## The stack

Four layers. Each rests only on the one below it.

| Layer | What it is | Where | Who proves it |
|---|---|---|---|
| 0. Equality | Birkhoff's five rules | Lean itself | nobody; it is the logic |
| 1. Laws | one class for one identity or one implication | `Aim/Algebra/Laws/`, bundled into rungs in `Structures/` | each number system, once (its certificate) |
| 2. Move lemmas | one named lemma for one move, one relation, one side, at the lowest rung that proves it | `Theorems/` today, `Arithmetic/` after ALG-005 | the user; these are the exercises |
| 3. Moves | a tactic: it picks the lemma, applies it, tidies | `Aim/Common/AimTactic.lean` | nobody; it holds no mathematics |

Layer 2 is the assembly. It is written once. Layer 3 is the language he
asked for.

**The rule that makes a move traceable.** A tactic may do three things and
no more:

1. **Pick.** Read the relation (`=`, `≠`, `≤`, `<`) and the side the term
   stands on, and choose the lemma of layer 2 for that case.
2. **Apply.** Use that lemma, forwards on a hypothesis, backwards on the
   goal.
3. **Tidy.** Rewrite the result with a fixed, named list of identities
   (drop `+ 0`, cancel `b + -b`, fold `a + -b` back to `a - b`).

Every lemma it may cite is public, has Mathlib's name, and is listed in
this note against the move. The tactic can be asked which ones it used
(see "Seeing the assembly").

### Layer 0: Birkhoff's rules are already in Lean

Compiled in scratch against the project.

| Rule | In words | In Lean |
|---|---|---|
| Reflexivity | `s = s` | `rfl` |
| Symmetry | from `s = t`, `t = s` | `h.symm` |
| Transitivity | from `s = t` and `t = u`, `s = u` | `h₁.trans h₂`, or a `calc` chain |
| Congruence | equal arguments give equal results | `congrArg f h`, `congr` |
| Substitution | a law holds with any terms put for its letters | applying the law to terms: `add_comm (s + t) u` |
| Replacement (follows from the five) | swap equals inside a larger statement | `rw [h]`, `rw [h] at hp` |

So "add `c` to both sides of an equation" is congruence and needs no
algebra at all: it is `congrArg (· + c) h`, true for any `+`. Taking `c`
*off* both sides is not one of the five rules. It is a law, cancellation,
and a structure has it or does not. That is the first place where the
rung matters.

### Layers 1 and 2: identities and implications

The pasted text makes one distinction that explains most of the ladder.

- **An identity** is an equation true for all values: `a + b = b + a`.
  Four rungs are defined by identities alone: `AddCommMonoid`,
  `AddCommGroup`, `CommSemiring`, `CommRing`. Birkhoff's theorem says the
  five rules reach every identity that holds in every structure of such
  a rung. For these four there is also a normal form (sort the terms,
  collect, cancel), and that is the licence for a solver on identities.
  `aim_algebra` computes part of that normal form and can still fail on
  a true identity.
- **An implication** is a law with a condition: `a + c = b + c → a = b`,
  or `a ≤ b → a + c ≤ b + c`. Rungs that add one: `AddCancelCommMonoid`,
  and the three order mixins. A move that rests on an implication goes
  one way unless the converse is also a law or a theorem.
- **A field is neither.** Its inverse law has the condition `a ≠ 0`, and
  `≠` is not an equation. Every move that divides carries a side
  condition for that reason, and no tactic can remove it.

## The general level: one operation, any symbol

Added 15 December 2026, after the user said: "I thought there was a more
generic structure to be done." He is right, and the first draft of this
note left it out. It anchored the moves at the classes written with `+`
and `*` and stopped there.

**It is already designed, and a part is written.** The design is
[relations-functions-maps.md](relations-functions-maps.md), section
"Operations" (track A of SET-001). A law is stated once, for an arbitrary
`op : BinaryOperation X`; `+`, `*`, `∪`, `∩` and composition are then cases
of one statement, and a theorem that follows from the laws alone is proved
once.

| | Written (8 December 2026) | In the design, not written |
|---|---|---|
| Laws of one operation | `Associative`, `Commutative`; `IsLeftIdentity`, `IsRightIdentity`, `IsIdentity`, `HasIdentity`; `IsLeftAbsorbing`, `IsRightAbsorbing`, `IsAbsorbing` | `Idempotent`; an inverse of one element (left, right, both); an inverse operation (left, right, both); `HasInverses`; a cancellable element (left, right, both); `LeftCancellative`, `RightCancellative`, `Cancellative` |
| Laws of two operations | `LeftDistributiveOver`, `RightDistributiveOver`, `DistributiveOver` | `Absorbs` |
| Laws of a unary operation | none | `Involutive`, `DistributesOver`, `Exchanges` |
| Laws on a subset | none | the `On` forms; a field's inverse is one, on the nonzero elements |
| Theorems proved once | an identity is unique; an absorbing element is unique; one side from the other under commutativity, for the identity and distributivity | an inverse is unique; inverses give cancellation; one side from the other for inverses and cancellation; two operations that absorb each other are idempotent |
| "This class is that general law" | 12 classes, one `_iff` theorem each | the classes for inverses and cancellation |

The two-sided law he asked for ("a Cancellative that is both") is in that
design as `op.Cancellative`, the conjunction of the two sides. The same
holds for `IsInverseOperation` and the rest.

**The stack with this level in it.**

| Layer | What it is |
|---|---|
| 0 | Equality: Birkhoff's rules |
| 1a | **A general law**: a statement about any operation, `op.Cancellative` |
| 1b | A class: that law at one notation, `IsAddLeftCancel X`. Lean finds it and `rw` can use it |
| 2a | **A theorem proved once**, from general laws: inverses give cancellation |
| 2b | A move lemma: that theorem at `+` or at `*`, with Mathlib's name, `add_left_cancel` |
| 3 | A move: the tactic |

A move is then traced in three steps: the tactic cites the move lemma,
the move lemma is the general theorem at one operation, and the general
theorem rests on general laws.

**Tried in scratch.** "Left inverses give left cancellation" was proved
once for any associative operation with a left identity. The version for
`+` in a group and the version for `*` in a group written with `*` are
then each two lines: name the inverse law of the operation, and `exact`
the general theorem. Neither depends on an axiom.

**What this level reaches, and what it does not.**

| Reached: said once, used at each operation | Not reached |
|---|---|
| The moves on `=` that use one operation: cancel a term, move a term across with the inverse, `neg_neg` and `inv_inv`, `neg_add_rev` and `mul_inv_rev`, `add_left_comm` and `mul_left_comm`, uniqueness of the identity and of an inverse | The moves on `≤` and `<` (tables B, C, D). They need an order and the law that the operation respects it; that is a law of an operation and a relation, and it is not in the design |
| The set identities: `∪` and `∩` are associative, commutative, idempotent, and absorb each other | `*` in a field. Its inverse exists only off zero, so its laws are the `On` forms and its lemmas are the `₀` ones |
| A group written with `*`, and composition of endomaps, when they come | Speed at the keyboard. A general law is longer to cite than `add_assoc`; the moves are what save typing |

**What it would change in this note.** Step 3 of the order of work (prove
the holes on `+`) splits in two: write the general theorem once, then
state the `+` lemma from it. For the families in the left column that is
one proof where there are two or three today. It does not replace the
classes or the names; proofs keep citing `add_assoc`.

## Left and right

His point, and what the algebra says about it.

- **In this ladder the side carries no mathematics.** The filing rule
  starts at `AddCommMonoid`, so `+` and `*` are commutative on every rung
  a lemma is filed at. Each right-hand lemma is the left-hand one after
  `add_comm`. That one line is the whole proof of the twin (compiled: the
  proof of `c + a ≤ c + b` from `add_le_add_left`).
- **So the side is the tactic's business.** A move is one word. The
  tactic tries the twin lemmas and takes the one that fits. `cancel_add`
  does this already.
- **Where it stops being true.** Composition of functions and
  multiplication of matrices are not commutative. There a left
  cancellation and a right cancellation are different facts and one can
  hold without the other. The side-blind move will not apply there, and
  should not.
- **The class.** The project has `IsAddLeftCancel` and
  `IsAddRightCancel`, both inside `AddCancelCommMonoid`. A single class
  for both compiles as a sketch (Mathlib's name is `IsCancelAdd`), and an
  `AddCancelCommMonoid` and an `AddCommGroup` each have it with no proof
  written. It would change no lemma. It is listed under "Open" as a
  choice of name, with the rename already noted as undecided in the laws
  note. **Written on 16 December 2026 under his name, `IsCancellable`**,
  in `Aim/Algebra/Laws/Operation.lean`; `AddCancelCommMonoid` extends it.

## Two forms of a move

A move turns a statement `S` into a statement `S'`.

| Form | Does | Needs |
|---|---|---|
| Hypothesis form, `move at h` | `h : S` becomes `h : S'` | `S → S'` |
| Goal form, `move` | the goal `S` becomes the goal `S'` | `S' → S` |

A move stated as `S ↔ S'` has both forms. A one-way move has one. **The
two forms can sit on different rungs.** "Add `c` to both sides":

| Relation | Hypothesis form rests on | Goal form rests on |
|---|---|---|
| `a = b` | congruence; any `+` | `add_right_cancel`; a cancellative `+` |
| `a ≤ b` | `add_le_add_left`; `IsOrderedAddMonoid` | `le_of_add_le_add_right`; an ordered `+` that also cancels, `IsOrderedCancelAddMonoid` |

Both rows compiled in scratch. On the natural numbers all four are
available. On a structure with `+` and no cancellation, only the
hypothesis form is.

## The moves

**How to read the state.** Read from Lean on 15 December 2026 by a script
that looked up 222 lemma names and ran `collectAxioms` on each: 103
proved, 35 proved and resting on an open proof below them, 64 stated with
a hole, 20 not found under that name.

- no mark: proved.
- `*`: proved, and `#print axioms` still shows `sorryAx` (it cites a
  lemma that is open).
- **H**: stated, the proof is a hole.
- **—**: not stated under that name.

The list of names was chosen by Claude from the earlier notes and from
Mathlib's names. It is not every lemma in the project.

"Rung" is the lowest rung that proves the move. Where the lemma's binders
today ask for more, the last column says so.

### A. Moves inside an expression

They rewrite a term wherever it stands, in a goal or a hypothesis. All
are identities.

| Move | Lemmas | Rung | Tactic today |
|---|---|---|---|
| Regroup and reorder | `add_assoc`, `add_comm`, `add_left_comm` H, `add_right_comm` H; `mul_assoc`, `mul_comm`, `mul_left_comm`, `mul_right_comm` H | `AddCommMonoid`; `CommMonoid` | none of its own; used inside the solvers |
| Drop an identity element | `add_zero`, `zero_add`, `mul_one`, `one_mul`, `mul_zero`, `zero_mul` | `AddCommMonoid`; `CommSemiring` | part of every tidy step |
| Cancel a term against its negative | `add_neg_cancel`, `neg_add_cancel`; next to another term: `add_neg_cancel_right` H, `neg_add_cancel_right` H, `add_neg_cancel_left` H, `neg_add_cancel_left` H | `AddCommGroup` | the procedure `cancelOpposites`, wherever the two stand |
| Cancel a factor against its inverse | `mul_inv_cancel₀`, `inv_mul_cancel₀`, `mul_div_cancel_right₀`, `mul_div_cancel_left₀`, `div_mul_cancel₀`, `div_self` H | `Field`, with `a ≠ 0` | part of the tidy step of `multiply_both_sides` and `divide_both_sides` |
| Unfold and fold `-` and `/` | `sub_eq_add_neg`, `div_eq_mul_inv` | `AddCommGroup`; `Field` | unfolds only; nothing folds back |
| Subtraction next to its term | `sub_add_cancel`, `add_sub_cancel`, `add_sub_cancel_right`, `add_sub_cancel_left`, `sub_self`, `sub_zero`, `zero_sub` H | `AddCommGroup` | none |
| Push a negation in | `neg_neg`, `neg_zero`, `neg_add_rev`, `neg_sub`, `neg_mul`, `mul_neg`, `neg_mul_neg` | `AddCommGroup`; `CommRing` | part of the tidy step |
| Expand, factor | `mul_add`, `add_mul`, `mul_sub`, `sub_mul` | `CommSemiring`; `CommRing` | `expand_products`, `factor_common` |
| Replace a part by an equal part | the five rules | any | `rewrite_expr old as new` |

### B. The same thing to both sides

Each is reversible, so each has both forms. The twins differ only in the
side.

| Move | Relation | `S → S'` | `S' → S` | Both, as `↔` | Rung |
|---|---|---|---|---|---|
| Add `c` (subtract: add `-c`) | `=` | congruence | `add_right_cancel`, `add_left_cancel` | `add_eq_add_iff_right`, `add_eq_add_iff_left` | cancellative `+` |
| | `≤` | `add_le_add_left`, `add_le_add_right` | `le_of_add_le_add_right`, `le_of_add_le_add_left` | `add_le_add_iff_right`, `add_le_add_iff_left` | `IsOrderedCancelAddMonoid` |
| | `<` | `add_lt_add_left`, `add_lt_add_right` * | `lt_of_add_lt_add_right`, `lt_of_add_lt_add_left` | `add_lt_add_iff_right`, `add_lt_add_iff_left` * | the same |
| Negate; the order turns round | `=` | congruence | | `neg_inj` H | `AddCommGroup` |
| | `≤` | `neg_le_neg` H | | `neg_le_neg_iff` H | and `IsOrderedAddMonoid` |
| | `<` | `neg_lt_neg` * | | `neg_lt_neg_iff` H | the same |
| Multiply by `c` | `=` | congruence | `mul_right_cancel₀`, `mul_left_cancel₀`; `c ≠ 0` | `mul_left_inj'`, `mul_right_inj'` | a `*` that cancels nonzero factors |
| | `≤`, `0 ≤ c` or `0 < c` | `mul_le_mul_of_nonneg_right` *, `mul_le_mul_of_nonneg_left` * | | `mul_le_mul_iff_of_pos_right` *, `mul_le_mul_iff_of_pos_left` H | `IsStrictOrderedRing` |
| | `<`, `0 < c` | `mul_lt_mul_of_pos_right` *, `mul_lt_mul_of_pos_left` * | | `mul_lt_mul_iff_of_pos_right` *, `mul_lt_mul_iff_of_pos_left` * | the same |
| | `c < 0`; the order turns round | `mul_le_mul_of_nonpos_right` *, `mul_lt_mul_of_neg_right` *, and the left twins * | | `mul_lt_mul_right_of_neg` *, `mul_lt_mul_left_of_neg` H | a ring, and the same mixin |
| Divide by `c` | `=` | | | `div_left_inj'` | `Field` |
| | `≤`, `<` | | | `div_le_div_iff_of_pos_right` H, `div_lt_div_iff_of_pos_right` H | `OrderedField` |
| Take reciprocals; the order turns round | `=` | | | `inv_inj` — | `Field` |
| | `≤`, `<`; both positive | `one_div_lt_one_div_of_lt` H | | `inv_le_inv₀` H, `inv_lt_inv₀` H | `OrderedField` |

**Tactics today:** `add_both_sides c at h`, `subtract_both_sides c at h`,
`multiply_both_sides c at h`, `divide_both_sides c at h`. Hypothesis form
only. None for negating or for reciprocals.

**Cancel** is the same table read from right to left, with no term to
name: `cancel_add` and `cancel_mul`, each on the goal or `at h`.

### C. Moving across

Coarse moves: each is "do the same to both sides, then tidy" proved once.
All are `↔`, so the goal form is `rw [lemma]` and the hypothesis form is
`rw [lemma] at h`. Compiled for `le_sub_iff_add_le`.

| Move | Lemmas | Rung |
|---|---|---|
| Move a term across `=` | `add_eq_iff_eq_sub`, `add_eq_iff_eq_sub_left`, `sub_eq_iff_eq_add` H | `AddCommGroup` |
| Move a term across `≤`, `<` | `le_sub_iff_add_le`, `sub_le_iff_le_add`, `lt_sub_iff_add_lt`, `sub_lt_iff_lt_add`, and the four with a prime | and `IsOrderedAddMonoid` |
| Compare with zero | `sub_eq_zero`, `sub_nonneg`, `sub_pos`, `sub_nonpos`, `sub_neg` | the same |
| Move a negation across | `neg_eq_iff_eq_neg`, `eq_neg_iff_add_eq_zero` H, `add_eq_zero_iff_eq_neg` H; `neg_le` H, `le_neg` H, `neg_lt` H, `lt_neg` H; `neg_nonneg` H, `neg_nonpos` H, `neg_pos` H, `neg_lt_zero` H | the same |
| Move a factor across `=` | `mul_eq_iff_eq_div`, `mul_eq_iff_eq_div_right`, `eq_div_iff` H, `div_eq_iff` H; all with `c ≠ 0` | `Field` |
| Move a factor across `≤`, `<` | `div_le_iff₀` H, `le_div_iff₀` H, `div_lt_iff₀` H, `lt_div_iff₀` H; all with `0 < c` | `OrderedField` |

**Tactics today:** none under this name. At a hypothesis,
`add_both_sides` and its tidy step give the same result in one line.
`cross_multiply` moves a denominator, through 11 private rules.

The last line of the pasted text belongs here. `a + b ≤ c ↔ a ≤ c - b`
is the same shape as its residuated law `a · b ≤ c ⟺ a ≤ c / b`: moving a
term across is one idea, and subtraction is what plays the part of the
residual in an ordered group.

### D. Two statements into one

One-way. Hypothesis form: two hypotheses give a third. Goal form: the
goal splits into two goals (`apply add_le_add`; compiled).

| Move | Lemmas | Rung |
|---|---|---|
| Add two equations | congruence. `congrArg₂` is Mathlib's and is not in the project (found 15 December 2026); today `rw [h₁, h₂]` on the goal | any `+` |
| Add two comparisons | `add_le_add`, `add_lt_add` *, `add_lt_add_of_le_of_lt` *, `add_lt_add_of_lt_of_le` | `IsOrderedAddMonoid` |
| Subtract crosswise | `sub_le_sub` *, `sub_lt_sub` * | `AddCommGroup`, the same mixin |
| Multiply two comparisons | `mul_le_mul` H, `mul_lt_mul` *, `mul_lt_mul'` * | `IsStrictOrderedRing` |
| Chain | `le_trans`, `lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt` | `Preorder` |
| Two `≤` into `=`; `≤` and `≠` into `<` | `le_antisymm`, `lt_of_le_of_ne`; `lt_of_le_not_ge` H | `PartialOrder`; `Preorder` |

**Tactics today:** `aim_order` chains any number of comparisons. Nothing
adds two. The section "The large step" proposes `add_expressions` for
the first two rows.

### E. Opening a statement

`↔` with an "and" or an "or" on the right.

| Move | Lemmas | Rung |
|---|---|---|
| Open an absolute value | `abs_lt` H, `abs_le` H, `lt_abs` H, `le_abs` H, `abs_sub_lt_iff` H | `AddCommGroup`, `LinearOrder`, `IsOrderedAddMonoid` |
| Remove an absolute value by sign | `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_neg` H | the same |
| Zero product | `mul_eq_zero` H, `mul_ne_zero` H | a `*` with no zero divisors |
| Negate a comparison | `not_lt`, `not_le` | `TotalOrder` |

**Tactic today:** `aim_abs` for the second row.

### F. On `↔` itself

Lean has these; no lemma is needed. Split it (`constructor`); rewrite
with it (`rw [h]`, replacement for statements); chain it (`calc` with
`↔`, as the proofs now in `Subtraction.lean` do); turn an implication
round (`contrapositive`, in `Aim/Common/AimTactic.lean`).

## What the tactics cite today

Read from the rule sets by script, after step 2 (see "Done: step 2").
"Private" is a lemma inside a `Rules.lean` file that no one can name from
outside it; the number before step 2 is in brackets.

| Tactic | Cites | Private |
|---|---|---:|
| `add_both_sides`, `subtract_both_sides` | `add_le_add_left`, `add_lt_add_left`, congruence, `add_eq_add_iff_right`; tidy: `aim_ring` (9 lemmas) and `cancelOpposites` | 0 |
| `cancel_add` | `aim_order_cancel`: 5 public `↔` lemmas of table B | 1 (2) |
| `multiply_both_sides` | `mul_lt_mul_iff_of_pos_right`, `mul_lt_mul_right_of_neg`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_right`, `mul_left_inj'`; tidy: `aim_fraction` (6) | 0 |
| `divide_both_sides` | `div_left_inj'`, `div_same_lt_iff_pos`, `div_same_lt_iff_neg`, `div_same_le_iff_pos`, `div_same_le_iff_neg`; tidy: `aim_fraction` | 0 |
| `cancel_mul` | `aim_factor_cancel`: 7 public | 3 (4) |
| `cross_multiply` | `aim_cross` | 11, all of it |
| `expand_products`, `factor_common` | `mul_add`, `add_mul`, `mul_sub`, `sub_mul` | 0 |
| `aim_abs` | `aim_abs_rule`: 10 public | 0 (1) |
| `aim_order` | `not_lt`, `not_le`, then `le_refl`, `le_trans`, `lt_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `le_of_lt`, `le_antisymm`, `ne_of_lt` | 0 |
| `aim_sub_order` | `le_of_le_of_diff_eq`, `lt_of_lt_of_diff_eq`, `aim_ring`, `aim_order_cancel`, `aim_order_sum` | 4 (6) |
| `aim_algebra` | all of the above and `aim_product` (15 public) | 0 (2) |

**Three findings.**

1. **24 private rules, in six rule sets, before step 2.** They are where
   a tactic cannot be traced. Each was read against the project's public
   lemmas and against the pinned Mathlib:

   | Private rule | Is the statement of | State of that public lemma |
   |---|---|---|
   | `ltRightIff`, `ltLeftIff` | `add_lt_add_iff_right`, `add_lt_add_iff_left` | proved; proved * |
   | `addLeftComm` | `add_left_comm` | H |
   | `cancelPos`, `cancelNeg` | `add_neg_cancel_left`, `neg_add_cancel_left` | H, H |
   | `cancel_le_pos_left` | `mul_le_mul_iff_of_pos_left` | H |
   | `cancel_lt_neg_left`, `cancel_le_neg_left` | `mul_lt_mul_left_of_neg`, `mul_le_mul_left_of_neg` | H, H |
   | `div_mul_swap` | `div_mul_eq_mul_div` | H |
   | `clear_div_eq_left_nonzero`, `clear_div_eq_right_nonzero` | `div_eq_iff`, `eq_div_iff` | H, H |
   | `clear_div_le_left_pos`, `clear_div_le_right_pos` | `div_le_iff₀`, `le_div_iff₀` | H, H |
   | `clear_div_lt_left_pos`, `clear_div_lt_right_pos` | `div_lt_iff₀`, `lt_div_iff₀` | H, H |
   | `clear_div_le_left_neg`, `clear_div_le_right_neg` | `div_le_iff_of_neg`, `le_div_iff_of_neg` | H, H |
   | `clear_div_lt_left_neg`, `clear_div_lt_right_neg` | `div_lt_iff_of_neg`, `lt_div_iff_of_neg` | H, H |
   | `cancelOuter`, `mul_left_comm`, `mul_eq_mul_left_iff`, `abs_abs`, `expand_coefficient` | nothing in the project | |

   So **17 private rules carry a proof of a statement whose public lemma
   is his open exercise**, two restate a lemma he has proved, and five
   restate nothing. The copies were made on purpose, so that the tactic
   would work without filling in his exercises. They are also the reason
   the tactic cannot be traced to lemmas he can see.

   *Corrected.* The first draft of this note said eleven and ten. It had
   matched only fourteen rules, by hand. Six of the ten it called
   unmatched are statements of his own lemmas in `Division.lean`,
   `Field.lean` and `Multiplication.lean`.
2. **Six public rules restate his open exercises too.** They are public
   and have names of their own, not Mathlib's:

   | Public rule in a `Rules.lean` file | Is the statement of | State |
   |---|---|---|
   | `add_eq_add_iff_right`, `add_eq_add_iff_left` | `add_left_inj`, `add_right_inj` (stated at the group; the rules ask only for cancellation) | H, H |
   | `div_same_lt_iff_pos`, `div_same_le_iff_pos` | `div_lt_div_iff_of_pos_right`, `div_le_div_iff_of_pos_right` | H, H |
   | `div_same_lt_iff_neg`, `div_same_le_iff_neg` | `div_lt_div_right_of_neg`, `div_le_div_right_of_neg` | H, H |

   That is 23 of his open exercises, private and public together, for
   which the tactic files already hold a proof.

   **27 December 2026:** done, on his instruction ("You may move the proof
   and ensure it fits to the new place in case the hypothesis have
   different names"). Each private rule of this table is removed, its
   proof is under the public name, and the tactics cite the public name.
   `ltLeftIff` and the three `cancel_…_left` rules were already proved
   under their public names and were only removed.
3. **The multiplication lemmas are filed too high.** Every one asks for
   `[OrderedField F]`. The moves of table B on `*` belong at
   `IsStrictOrderedRing`, where the integers and the natural numbers can
   use them. That is step 4 of ALG-005, not done for `Multiplication/`.

## What would have to be built

### Lemmas (his, and an accelerant)

- **The holes of tables A to E:** 47 of the 64 in the list looked up.
  By table: A 9, B 11, C 17, D 2, E 8. The other 17 holes on the list
  are named by no table above (`add_left_inj` and `add_right_inj` of
  finding 2, signs
  of quotients, halves, the numeral `2`, three order lemmas, two on
  `abs`).
- **Not stated:** `inv_inj`, and the `↔` forms that tables B and C lack.
- **The 18 private rules that remain, and the six public copies.** Each
  restates a lemma of his. It is retired when that lemma is proved and
  rests on nothing open, and the tactic then cites his.

### Laws (two classes, if the integers are to have the moves on `*`)

Cancelling a nonzero factor and the zero product are *theorems* in a
field, because it has inverses. In the integers and the natural numbers
they are *laws*: nothing below proves them. Two classes, with Mathlib's
names, compiled as a sketch, and a field has the first with a two-line
proof from lemmas already proved:

- `IsCancelMulZero`: `a ≠ 0 → a * b = a * c → b = c`, and its twin.
- `NoZeroDivisors`: `a * b = 0 → a = 0 ∨ b = 0`.

This is the "domain" of the pasted table. It can wait for the integers.

### Tactics (the metaprogramming)

| Change | Size |
|---|---|
| Goal forms for the four "both sides" moves: the same word with no `at h` | small; the `↔` lemmas of table B exist |
| The tidy step folds `a + -b` back to `a - b` | small; removes the commonest complaint |
| `negate_both_sides`; `take_reciprocals` | small, after their lemmas |
| A move-across word, with the term named: goal and hypothesis | medium; it must find the term on either side |
| A word that adds two hypotheses, and the goal form that splits | medium |
| The tactics read their lemmas from a table kept in Lean, not from names written inside the tactic | larger; see below |

### Seeing the assembly

Two ways to make a move show what it did. Neither is compiled.

- **A `?` form of each move**, as `simp?` is to `simp`.
  `add_both_sides? b at h` would offer, to click, the lines it stands
  for: `replace h := add_le_add_left h b`, then
  `rw [sub_add_cancel, zero_add] at h`. Lean's `simp` already records
  the lemmas it used; that is what `simp?` prints.
- **A registry.** Each move lemma is tagged with its move
  (`@[aim_move add_both_sides]`). The tactic looks its lemmas up by the
  tag. A command prints the table of this note from the tags, so the
  table cannot drift from the tactics, and a move with a hole below it
  can be flagged. This is the `aim_move` attribute of the earlier notes,
  put to work.

## Corrections to the pasted text

- "A / B = C ⟺ A = B · C ∧ B ≠ 0". In Lean `B ≠ 0` is a condition that
  is supplied, not a conclusion: `div_eq_iff` is
  `b ≠ 0 → (a / b = c ↔ a = c * b)`. In this project `0⁻¹` has no stated
  value at all (decided 15 December 2026), so nothing can be said of
  `A / 0`.
- "`mul_left_cancel₀ : a ≠ 0 → (a * b = a * c ↔ b = c)`". That name is
  the implication. The `↔` is `mul_right_inj'`.
- `add_left_cancel_iff`, `eq_sub_iff_add_eq`: Mathlib names, not looked
  up in the pinned Mathlib for this note. The project states the second
  as `add_eq_iff_eq_sub`, read from the other side.
- Birkhoff's rules are about `=`. They say nothing of `≤` and `<`, where
  most of his proofs are. For those the base layer is the order laws and
  the three mixins, and a comparison is not preserved by every operation:
  multiplying by a negative turns it round.
- Quasigroups, loops and residuated lattices are in its table. The
  project has none of them and no move here needs one.

## An order, if this is taken up

Each step can be the last one done.

1. Settle the names of the moves (the "Open" list).
2. **Done, 15 December 2026, as far as it could go** (see "Done: step
   2"): public names for the private rules that restate nothing. The
   copies that restate his exercises stay; removing one means either
   proving his exercise for him or resting the tactic on a hole.
3. Prove the holes of tables B and C on `+`: 15, in `Negation.lean` and
   `Operation.lean`. His proofs. Then the 23 holes that a rule restates,
   and each rule goes as its lemma is proved.
4. Goal forms, and the fold back to `-`.
5. The `?` form.
6. Multiplication, after ALG-005 step 4 has moved it to its rung.
7. The registry.

## Open

1. **Names of the moves.** Keep `add_both_sides` and its fellows and add
   words in the same style, or rename the set now. (The names were left
   open in the working notes, Q356.)
2. **One class for both cancellations**: done on 16 December 2026 as
   `IsCancellable`, his name. Still open: the rename of `IsAddLeftCancel`
   and `IsAddRightCancel` to Mathlib's `IsLeftCancelAdd` and
   `IsRightCancelAdd`. The other pairs were done the same day:
   `IsAddIdentity`, `IsMulIdentity`, `IsAddInverse`, `IsMulInverse`,
   `IsMulAbsorbing`, `IsDistrib`.
3. **May a move be used to prove a move lemma?** Lean's imports already
   forbid a circle. The question is one of learning: a lemma of table B
   proved by `aim_sub_order` is proved, and he has not written its
   steps.
4. **The `?` form, the registry, both, or neither.**
5. **Scaffolding against proving.** 321 of the 643 proofs under
   `Aim/Algebra` are open (`proof_status.py --folder Algebra`, 15
   December 2026), and his rule is to prove before building.
   Steps 2 and 3 are proving and tidying. Steps 4 to 7 are building.

6. **The 23 copies. Decided, 15 December 2026:** "Keep the copies". The
   tactic files hold a proof of 23 statements that are his open
   exercises. Each copy stays until he has proved its lemma and that
   lemma rests on nothing open; then the copy is removed and the tactic
   cites his. No copy's proof is put into his exercise.

7. **The general level.** The user, 15 December 2026: "I'm willing to
   pause here for the acceleration it will provide." What is to be built
   is "The build list" above. Open on it: whether the list is right, and
   who writes parts 1 to 4. His answer on the same day: "That is a lot
   of stuff", and the list stays as the fine level ("There are still the
   finer grain algebraic ones").

8. **The large step.** His `add_expressions`, in the section "The large
   step" above: an orchestrator over the fine level with a small solver.
   Prototyped in scratch. Open: the names, the term or tactic form, and
   whether to build it now and before the build list.

## Done: step 2 (15 December 2026)

The user: "Yes, start step 2".

**Made public, with Mathlib's name where Mathlib has the statement**
(each looked up in the pinned Mathlib of `validation/mathlib` by a script
that prints the statement):

| Was private | Is | File | Mathlib's statement |
|---|---|---|---|
| `cancelOuter` | `add_neg_cancel_comm_assoc` | `Addition/Rules.lean` | the same: `a + (b + -a) = b` |
| `mul_left_comm` | `mul_left_comm` | `Multiplication/Rules.lean` | the same |
| `mul_eq_mul_left_iff` | `mul_right_inj'` | `Multiplication/Rules.lean` | the same, at a `*` that cancels nonzero factors on the left |
| `abs_abs` | `abs_abs` | `AbsoluteValue/Rules.lean` | the same |
| `expand_coefficient` | `ofNat_eq_numeral_add_one` | `Multiplication/Rules.lean` | none; it is about the project's `numeral`, so the name is by the project's rule |

Each has a docstring and writes its own binders. The binders are the ones
the private rule had, so that no tactic changes what it can do; lowering
them to a rung is ALG-005 step 4.

**Retired:** the private `ltRightIff`. The rule set `aim_order_cancel`
now holds his `add_lt_add_iff_right`, which is proved and rests on
nothing open.

**Kept:** the private `ltLeftIff`. His `add_lt_add_iff_left` is proved,
but its proof still rests on an open proof below it; a comment in the
file says so.

**Not done, and why.** The other 17 private rules and the six public
copies restate his open exercises. To remove one, either his exercise is
proved for him with the tactic's proof, or the tactic cites his hole and
every proof made with it rests on `sorry`. Neither is tidying. He decided
the same day to keep the copies (point 6 of "Open").

**Count.** Private rules: 24 before, 18 after.

**Evidence.** `lake build` passes (276 jobs). All 18 files under `tests/`
compile with no error. `check_conventions.py` passes (301 files).
`#print axioms`: `add_neg_cancel_comm_assoc`, `mul_right_inj'` and
`ofNat_eq_numeral_add_one` depend on no axiom; `abs_abs` on `propext`;
`mul_left_comm` on `propext` and `Quot.sound`, through `ac_rfl`.
The rule sets were listed again by script and hold the public names.

## Evidence

- `lake env lean` on four scratch files, exit 0: the census of 222
  names; the contents of the ten rule sets and the label `aim_order_step`;
  the sketches (the five rules as Lean terms, `IsCancelAdd`,
  `IsCancelMulZero` with the field's instance, `NoZeroDivisors`, both
  forms of "add `c`" for `=` and `≤`, the twin by commutativity, the two
  forms of "add two comparisons", "move a term across" by `rw`).
- Not compiled: any tactic change, the `?` form, the registry.
- The census read the compiled project as it stood. `Subtraction.lean`
  was being edited by someone else during the session: at its start the
  file had 31 holes, and at the census it had none.
