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
  note.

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
| Add two equations | congruence, `congrArg₂` | any `+` |
| Add two comparisons | `add_le_add`, `add_lt_add` *, `add_lt_add_of_le_of_lt` *, `add_lt_add_of_lt_of_le` | `IsOrderedAddMonoid` |
| Subtract crosswise | `sub_le_sub` *, `sub_lt_sub` * | `AddCommGroup`, the same mixin |
| Multiply two comparisons | `mul_le_mul` H, `mul_lt_mul` *, `mul_lt_mul'` * | `IsStrictOrderedRing` |
| Chain | `le_trans`, `lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt` | `Preorder` |
| Two `≤` into `=`; `≤` and `≠` into `<` | `le_antisymm`, `lt_of_le_of_ne`; `lt_of_le_not_ge` H | `PartialOrder`; `Preorder` |

**Tactics today:** `aim_order` chains any number of comparisons. Nothing
adds two.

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
round (`contrapositive`, in `Aim/Common/Tactics.lean`).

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
2. **One class for both cancellations**, `IsCancelAdd`, and with it the
   rename of `IsAddLeftCancel` and `IsAddRightCancel` to Mathlib's
   `IsLeftCancelAdd` and `IsRightCancelAdd`.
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
