# `recursion`: definition by recursion on a Peano system

Entry 1 of the [proof log](README.md). Started 16 December 2026.

| | |
|---|---|
| Theorem | Feferman, *The Number Systems*, Chapter 3, §3.1, Theorem 3.4, pp. 68–70 (PDF pages 84–86). The proof there was read on 16 December 2026. |
| Lean name | `recursion` in [Aim/PeanoSystem/Theorems/Recursion.lean](../../Aim/PeanoSystem/Theorems/Recursion.lean), line 39 |
| Rests on it | the definition `recurse`, and 9 proved theorems, among them `recurse_base` and `recurse_succ` |
| English proof | written, 16 December 2026; not yet checked by William |
| Lean proof | open |

## The statement

Let $N$ be a Peano system, with base element $\mathrm{base}$ and successor
map $\mathrm{succ}$. Let $X$ be a type, $a$ an element of $X$, and $f$ a
function from $X$ to $X$. Then there is a function $g$ from $N$ to $X$ such
that

1. $g(\mathrm{base}) = a$, and
2. $g(\mathrm{succ}\ n) = f(g(n))$ for every $n$ in $N$.

In Lean, as the file has it:

```lean
theorem recursion (a : X) (f : X → X) :
    ∃ g : N → X, g PeanoSystem.base = a ∧ ∀ n, g (succ n) = f (g n)
```

## What may be used

The three axioms of a Peano system, from
[PeanoSystem.lean](../../Aim/PeanoSystem/Interface/PeanoSystem.lean):

| Name here | Lean name | Statement |
|---|---|---|
| P1 | `PeanoSystem.base_not_succ` | $\mathrm{base} \ne \mathrm{succ}\ n$ for every $n$ |
| P2 | `PeanoSystem.succ_injective` | if $\mathrm{succ}\ m = \mathrm{succ}\ n$ then $m = n$ |
| P3 | `PeanoSystem.induction` | if $P(\mathrm{base})$, and $P(n)$ implies $P(\mathrm{succ}\ n)$ for every $n$, then $P(n)$ for every $n$ |

One fact about pairs: $\langle p, q \rangle = \langle r, s \rangle$ if and
only if $p = r$ and $q = s$.

## Feferman's letters and ours

| Feferman | Here | What it is |
|---|---|---|
| $(P, \mathrm{Sc}, 1)$ | $N$, $\mathrm{succ}$, $\mathrm{base}$ | the Peano system |
| $S$ | $X$ | where the values lie |
| $c$ | $a$ | the starting value |
| $G$ | $f$ | the step |
| $F$ | $F$, then $g$ | the smallest closed relation, then the function it is |
| $W$ | $W$ | a relation between $N$ and $X$ |
| $M$ | $M$ | the collection of closed relations |
| (ii)′, (iii)′ | C1, C2 | the two conditions of "closed" |

Feferman's numbers (1) to (10) are given beside the steps.

Three differences from the book:

- Feferman's theorem says "there is a unique function". The Lean statement
  is existence only. Uniqueness is his Part 2; in the file it is the
  commented statement `recursion_unique`, and it is not part of this entry.
- His condition (i), that the domain of $F$ is $P$ and its range is inside
  $S$, is not a step here. A function from $N$ to $X$ has it by its type.
- He proves (8) inside the induction step of (7), for the $x$ of that step.
  The proof of (8) does not use the induction hypothesis, so here it is
  Step 6, a lemma of its own, proved for every $n$.

## Definitions

**Relation.** A relation between $N$ and $X$ is a set of pairs
$\langle n, x \rangle$ with $n$ in $N$ and $x$ in $X$.

**Closed.** A relation $W$ between $N$ and $X$ is *closed* when

- C1. $\langle \mathrm{base}, a \rangle \in W$, and
- C2. for every $n$ in $N$ and every $x$ in $X$, if
  $\langle n, x \rangle \in W$ then
  $\langle \mathrm{succ}\ n, f(x) \rangle \in W$.

**The relation $F$.** Let $M$ be the collection of all closed relations
between $N$ and $X$, and let $F$ be the intersection of $M$. That is, for
every $n$ in $N$ and every $x$ in $X$,

$$\langle n, x \rangle \in F \iff \text{for every closed relation } W,\ \langle n, x \rangle \in W.$$

This is Feferman's (1).

## The proof

### Step 1. $F$ is inside every closed relation. (Feferman (2))

**Claim.** If $W$ is closed then $F \subseteq W$.

**Proof.** Let $W$ be closed and let $\langle n, x \rangle \in F$. By the
definition of $F$, $\langle n, x \rangle$ is in every closed relation, and
$W$ is one. So $\langle n, x \rangle \in W$. ∎

### Step 2. $F$ has C1. (Feferman (3))

**Claim.** $\langle \mathrm{base}, a \rangle \in F$.

**Proof.** Let $W$ be any closed relation. By C1 for $W$,
$\langle \mathrm{base}, a \rangle \in W$. Since $W$ was arbitrary,
$\langle \mathrm{base}, a \rangle$ is in every closed relation, which is
the definition of $\langle \mathrm{base}, a \rangle \in F$. ∎

### Step 3. $F$ has C2. (Feferman (4))

**Claim.** For every $n$ and $x$, if $\langle n, x \rangle \in F$ then
$\langle \mathrm{succ}\ n, f(x) \rangle \in F$.

**Proof.** Let $\langle n, x \rangle \in F$, and let $W$ be any closed
relation. By Step 1, $\langle n, x \rangle \in W$. By C2 for $W$,
$\langle \mathrm{succ}\ n, f(x) \rangle \in W$. Since $W$ was arbitrary,
$\langle \mathrm{succ}\ n, f(x) \rangle \in F$. ∎

Steps 2 and 3 together say that $F$ is closed. With Step 1, $F$ is the
smallest closed relation.

### Step 4. Every $n$ is related to at least one $x$. (Feferman (10))

**Claim.** For every $n$ in $N$ there is an $x$ in $X$ with
$\langle n, x \rangle \in F$.

**Proof.** By induction (P3) on $n$, with $P(n)$ the statement "there is an
$x$ with $\langle n, x \rangle \in F$".

*Base.* By Step 2, $\langle \mathrm{base}, a \rangle \in F$. So $x = a$
shows $P(\mathrm{base})$.

*Successor.* Let $n$ be in $N$ and assume $P(n)$: there is an $x$ with
$\langle n, x \rangle \in F$. By Step 3,
$\langle \mathrm{succ}\ n, f(x) \rangle \in F$. So $f(x)$ shows
$P(\mathrm{succ}\ n)$. ∎

### Step 5. The base is related to $a$ only. (Feferman (6))

**Claim.** For every $z$ in $X$, if $\langle \mathrm{base}, z \rangle \in F$
then $z = a$.

**Proof.** By contradiction. Suppose $\langle \mathrm{base}, z \rangle \in F$
and $z \ne a$. Let $W$ be $F$ with that one pair removed:

$$\langle n, x \rangle \in W \iff \langle n, x \rangle \in F \text{ and } \langle n, x \rangle \ne \langle \mathrm{base}, z \rangle.$$

We show that $W$ is closed.

*C1 for $W$.* By Step 2, $\langle \mathrm{base}, a \rangle \in F$. Since
$a \ne z$, $\langle \mathrm{base}, a \rangle \ne \langle \mathrm{base}, z \rangle$.
So $\langle \mathrm{base}, a \rangle \in W$.

*C2 for $W$.* Let $\langle u, y \rangle \in W$. Then
$\langle u, y \rangle \in F$, so by Step 3,
$\langle \mathrm{succ}\ u, f(y) \rangle \in F$. By P1,
$\mathrm{base} \ne \mathrm{succ}\ u$, so
$\langle \mathrm{succ}\ u, f(y) \rangle \ne \langle \mathrm{base}, z \rangle$.
So $\langle \mathrm{succ}\ u, f(y) \rangle \in W$.

So $W$ is closed, and by Step 1, $F \subseteq W$. But
$\langle \mathrm{base}, z \rangle \in F$, so
$\langle \mathrm{base}, z \rangle \in W$, which by the definition of $W$
says $\langle \mathrm{base}, z \rangle \ne \langle \mathrm{base}, z \rangle$.
That is false. Hence $z = a$. ∎

### Step 6. A pair at a successor comes from a pair one step back. (Feferman (8))

**Claim.** For every $n$ in $N$ and every $w$ in $X$, if
$\langle \mathrm{succ}\ n, w \rangle \in F$ then there is a $z$ in $X$ with
$\langle n, z \rangle \in F$ and $w = f(z)$.

**Proof.** By contradiction. Suppose
$\langle \mathrm{succ}\ n, w \rangle \in F$ and there is no such $z$: for
every $z$ with $\langle n, z \rangle \in F$, $w \ne f(z)$. Call this
supposition (★). Let $W$ be $F$ with that one pair removed:

$$\langle m, x \rangle \in W \iff \langle m, x \rangle \in F \text{ and } \langle m, x \rangle \ne \langle \mathrm{succ}\ n, w \rangle.$$

We show that $W$ is closed.

*C1 for $W$.* By Step 2, $\langle \mathrm{base}, a \rangle \in F$. By P1,
$\mathrm{base} \ne \mathrm{succ}\ n$, so
$\langle \mathrm{base}, a \rangle \ne \langle \mathrm{succ}\ n, w \rangle$.
So $\langle \mathrm{base}, a \rangle \in W$.

*C2 for $W$.* Let $\langle u, y \rangle \in W$. Then
$\langle u, y \rangle \in F$, so by Step 3,
$\langle \mathrm{succ}\ u, f(y) \rangle \in F$. It remains to show that
$\langle \mathrm{succ}\ u, f(y) \rangle \ne \langle \mathrm{succ}\ n, w \rangle$.
Suppose they are equal. Then $\mathrm{succ}\ u = \mathrm{succ}\ n$ and
$f(y) = w$. By P2, $u = n$. So $\langle n, y \rangle \in F$ and
$w = f(y)$, which contradicts (★) with $z = y$. So the two pairs are not
equal, and $\langle \mathrm{succ}\ u, f(y) \rangle \in W$.

So $W$ is closed, and by Step 1, $F \subseteq W$. But
$\langle \mathrm{succ}\ n, w \rangle \in F$, so
$\langle \mathrm{succ}\ n, w \rangle \in W$, which by the definition of $W$
says $\langle \mathrm{succ}\ n, w \rangle \ne \langle \mathrm{succ}\ n, w \rangle$.
That is false. Hence there is a $z$ with $\langle n, z \rangle \in F$ and
$w = f(z)$. ∎

### Step 7. Every $n$ is related to at most one $x$. (Feferman (5), (7), (9))

**Claim.** For every $n$ in $N$ and every $z_1$, $z_2$ in $X$, if
$\langle n, z_1 \rangle \in F$ and $\langle n, z_2 \rangle \in F$ then
$z_1 = z_2$.

**Proof.** By induction (P3) on $n$, with $P(n)$ the statement "for every
$z_1$ and $z_2$, if $\langle n, z_1 \rangle \in F$ and
$\langle n, z_2 \rangle \in F$ then $z_1 = z_2$".

*Base.* Let $\langle \mathrm{base}, z_1 \rangle \in F$ and
$\langle \mathrm{base}, z_2 \rangle \in F$. By Step 5, $z_1 = a$ and
$z_2 = a$. So $z_1 = z_2$.

*Successor.* Let $n$ be in $N$ and assume $P(n)$. Let
$\langle \mathrm{succ}\ n, w_1 \rangle \in F$ and
$\langle \mathrm{succ}\ n, w_2 \rangle \in F$. By Step 6 there are $z_1$
and $z_2$ with

- $\langle n, z_1 \rangle \in F$ and $w_1 = f(z_1)$,
- $\langle n, z_2 \rangle \in F$ and $w_2 = f(z_2)$.

By $P(n)$, $z_1 = z_2$. So $w_1 = f(z_1) = f(z_2) = w_2$. This is
$P(\mathrm{succ}\ n)$. ∎

### Step 8. The function $g$.

By Step 4 and Step 7, for every $n$ in $N$ there is exactly one $x$ in $X$
with $\langle n, x \rangle \in F$. Let $g(n)$ be that $x$. Then $g$ is a
function from $N$ to $X$, and it has two properties:

- G1. $\langle n, g(n) \rangle \in F$ for every $n$. (This is how $g(n)$
  was chosen.)
- G2. If $\langle n, x \rangle \in F$ then $x = g(n)$. (By G1 and Step 7.)

### Step 9. $g(\mathrm{base}) = a$.

By Step 2, $\langle \mathrm{base}, a \rangle \in F$. By G2,
$a = g(\mathrm{base})$. ∎

### Step 10. $g(\mathrm{succ}\ n) = f(g(n))$ for every $n$.

Let $n$ be in $N$. By G1, $\langle n, g(n) \rangle \in F$. By Step 3,
$\langle \mathrm{succ}\ n, f(g(n)) \rangle \in F$. By G2,
$f(g(n)) = g(\mathrm{succ}\ n)$. ∎

Steps 9 and 10 are the two conditions of the theorem, so $g$ is the
function asked for. ∎

## Which step uses what

| Step | Claim, in short | Uses |
|---|---|---|
| 1 | $F \subseteq W$ for closed $W$ | the definition of $F$ |
| 2 | $F$ has C1 | the definition of $F$ |
| 3 | $F$ has C2 | Step 1, the definition of $F$ |
| 4 | at least one $x$ | P3, Steps 2 and 3 |
| 5 | at the base, only $a$ | P1, Steps 1, 2 and 3 |
| 6 | a successor pair comes from one step back | P1, P2, Steps 1, 2 and 3 |
| 7 | at most one $x$ | P3, Steps 5 and 6 |
| 8 | the function $g$ | Steps 4 and 7 |
| 9 | $g(\mathrm{base}) = a$ | Steps 2 and 8 |
| 10 | $g(\mathrm{succ}\ n) = f(g(n))$ | Steps 3 and 8 |

Each axiom is used: P1 in Steps 5 and 6, P2 in Step 6, P3 in Steps 4 and 7.
The plan at the top of `Recursion.lean` has the same six stages: its
stages 1 and 2 are the definitions, 3 is Steps 2 and 3, 4 is Step 4, 5 is
Steps 5 to 7, and 6 is Steps 8 to 10.

## Remarks

**That a closed relation exists is not needed.** Feferman notes that
$P \times S$ is closed. The proof never uses it: every step that speaks of
a closed relation starts from "let $W$ be closed" or builds one.

**Steps 5 and 6 without contradiction.** Both steps remove one pair from
$F$ and reach a contradiction. The same relation can be written by what it
keeps, and then no contradiction is needed. This is not in Feferman; it is
Claude's variant, set down here as a choice for the Lean.

- Step 5: let $\langle n, x \rangle \in W$ mean
  "$\langle n, x \rangle \in F$, and if $n = \mathrm{base}$ then $x = a$".
  Then $W$ is closed (C2 by P1), so $F \subseteq W$, and
  $\langle \mathrm{base}, z \rangle \in F$ gives $z = a$ at once.
- Step 6: let $\langle m, x \rangle \in W$ mean
  "$\langle m, x \rangle \in F$, and either $m = \mathrm{base}$, or there
  are $k$ and $z$ with $m = \mathrm{succ}\ k$, $\langle k, z \rangle \in F$
  and $x = f(z)$". Then $W$ is closed, so $F \subseteq W$. For
  $\langle \mathrm{succ}\ n, w \rangle \in F$ the first case is ruled out
  by P1, and in the second P2 gives $k = n$.

## To settle before the Lean

These are questions, not decisions.

1. **What a relation between $N$ and $X$ is in Lean.** `Recursion.lean`
   imports only the Peano system interface. The project's relations are
   under `Aim/Relations/`; a two-place property `N → X → Prop` needs no
   import.
2. **Direct, or through the layers of IND-001.** IND-001 in
   [TODO.md](../../TODO.md) has `recursion` proved from a generated set
   (layer 1, proved) and "a total single-valued relation is the graph of a
   function" (layer 2, `Relation.total_and_singleValued_iff` in
   `Relations/Functions/Theorems/Graph.lean`, open). The proof above is Feferman's,
   direct. In the layered proof Steps 1 to 3 come from the generated set
   and Step 8 from the graph theorem; Steps 4 to 7 are the same.
3. **Step 8 chooses.** "Let $g(n)$ be that $x$" takes a function out of
   "for every $n$ there is an $x$". In Lean that is `Classical.choose`,
   which the file already uses for `recurse`.
4. **With contradiction or without**, for Steps 5 and 6 (the remark above).

## Troubles

None yet. Questions and errors met while working this proof go here, dated.
