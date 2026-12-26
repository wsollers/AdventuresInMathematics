# Suppes 3.5: the domain of a union

Handwritten worksheet, first part, written 9 December 2026.

| | |
|---|---|
| Theorem | Suppes, Theorem 5, p. 60 |
| Lean name | `domain_union` in `Aim/Relations/Relation/Theorems/Relation.lean` |
| Drive file | `Suppes-3.5 (1).pdf`, id `1su6MwUgayfkPow-z3EYBVeE4vlOqfOkw` |
| Local copy | `output/pdf/analysis-worksheets/returned/Suppes-3.5 (1).pdf` |
| Pages with writing | 1 (Problem), 2 (Given), 3 (Scratch 1), 7 (Proof 1) |
| Status | Direction $\subseteq$ started and not yet correct; direction $\supseteq$ not written |

The transcript copies the handwriting as written, mistakes included. It was
made by a smaller model and then checked against the page images; the
checked readings are listed under "Reading notes".

## Transcript

### Page 1, Problem

$\mathcal{D}(A \cup B) = \mathcal{D}A \cup \mathcal{D}(B)$

Let $A, B$ be relations.
The the Domain of $(A \cup B)$ is equal
to Domain $A$ $\cup$ Domain of $B$.
"The domain of the Union is the
union of domains"

*Note* and *To prove* are empty. The statement in words is written in the
Problem area.

### Page 2, Given

$A$, $B$ Relations

### Page 3, Scratch 1 of 4

$A$, $B$. Style of Proof Extension

$\operatorname{dom} A \mapsto \operatorname{ran} A \equiv A$

$=$ is $\subseteq\ \rightarrow\ \leftarrow\ \supseteq$

i) Assume H1
   Show $\subseteq$

ii) Assume H2
   Show $\supseteq$

Since i and ii [a line, left unfinished]

Subset proved by Arbitrary Element

### Page 7, Proof 1 of 2

Let $A$ and $B$ be Relations.

Then $\mathcal{D}(A \cup B) = \mathcal{D}(A) \cup \mathcal{D}(B)$.

i) $\subseteq$ It suffices to show that
$\mathcal{D}(A \cup B) \subseteq \mathcal{D}(A) \cup \mathcal{D}(B)$.

Let $d \in \mathcal{D}(A \cup B)$ then

$d \in \mathcal{D}(A \cup B)$

Recall a relation [inserted above the line with a caret: $R : X \times Y$] is the
set $R := \{\langle x, y\rangle \mid x \in X \land y \in Y\}$

Therefore the Union of
two Relations is the
set of the Union of their
ordered Pairs.

Hence $A \cup B := \{\langle x, y\rangle \mid x \in \operatorname{dom} A \lor x \in \operatorname{dom} B,\ y \in \operatorname{ran} A \lor y \in \operatorname{ran} B\}$

Therefore $\mathcal{D}(A \cup B) = \operatorname{dom} A \cup \operatorname{dom} B$
$= \mathcal{D}(A) \cup \mathcal{D}(B)$

## Reading notes

The smaller model's transcript had every word and formula in the right
place and invented nothing. It marked 22 doubts. These are the readings
settled by looking at the pages:

| Place | Smaller model | Checked reading |
|---|---|---|
| p. 1, line 4 | Domain of $R$[?] | Domain of $B$ |
| p. 2 | Rel[?]tions | Relations |
| p. 3, i) and ii) | Assume $\vdash 1$ [?], $\vdash 2$ [?] | Assume H1, Assume H2 |
| p. 7, line 2 | Th[?]d[?] | Then |
| p. 7, "Recall a relation" | a superscript mark, unread | a caret inserting $R : X \times Y$ from the line above |
| p. 7, "Hence" line | $x \in \operatorname{dom} A \cup x \in \operatorname{dom} B$ | $\lor$: the mark is a pointed V between two statements |

Still a reading and not certain: H1 and H2 on page 3, and $\lor$ against
$\cup$ in the "Hence" line.

## Review, 9 December 2026

What is right: the plan on the scratch page. Equality of sets is two
inclusions, and each inclusion is proved by an arbitrary element. The proof
page starts that way: "Let $d \in \mathcal{D}(A \cup B)$".

T1. **A relation is not the whole product.** Page 7 says a relation is the
set $\{\langle x, y\rangle \mid x \in X \land y \in Y\}$. That set is
$X \times Y$, every pair. A relation from $X$ to $Y$ is any subset of it:
some pairs, chosen. The scratch line
$\operatorname{dom} A \mapsto \operatorname{ran} A \equiv A$ is the same
idea, and it is the root of T2. Status: open.

T2. **The "Hence" line is false.** The set written there is
$(\operatorname{dom} A \cup \operatorname{dom} B) \times (\operatorname{ran} A \cup \operatorname{ran} B)$,
which can be larger than $A \cup B$. Take $A = \{\langle 1, 2\rangle\}$ and
$B = \{\langle 3, 4\rangle\}$. Then $\langle 1, 4\rangle$ satisfies the
condition written, and it is in neither $A$ nor $B$. A relation is not
recovered from its domain and its range. Status: open.

T3. **The element $d$ is dropped.** After "Let $d \in \mathcal{D}(A \cup B)$"
the next line repeats it, and the argument then talks about whole sets and
ends with the equality that was to be proved. The arbitrary-element plan
needs the next line to say what $d \in \mathcal{D}(A \cup B)$ means by the
definition of domain (in Lean, `mem_domain_iff`), and to carry $d$ to
$d \in \mathcal{D}(A) \cup \mathcal{D}(B)$. Status: open.

Q1 (9 December 2026, on T1 and T2). His words: "Ra \subset Ad x Ar and Rb
\subset Bd x Br. Ie sort of assumed total there. Which would change the
membership tests to being a member of ran Ra etc..."

- Right: $A \subseteq \operatorname{dom} A \times \operatorname{ran} A$. The
  proof page had used $=$ where only $\subseteq$ holds.
- The word: what was assumed is not "total". Total says every $x$ has at
  least one partner. What was assumed is that every $x$ in the domain is
  paired with every $y$ in the range, that the relation is the full product.
- The trap that remains: $x \in \operatorname{dom} A$ and
  $y \in \operatorname{ran} A$ together still do not give
  $\langle x, y\rangle \in A$. With $A = \{\langle 1,2\rangle, \langle 3,4\rangle\}$,
  $1 \in \operatorname{dom} A$ and $4 \in \operatorname{ran} A$, and
  $\langle 1,4\rangle \notin A$. Membership in the domain and range is
  necessary for a pair to be in $A$, not sufficient. The only test for
  $\langle x, y\rangle \in A$ is $A$ itself.
- His conclusion, same day: "It shouldn't be tersting pair member by
  components. Just pair exists in the set." Right. One precision for the
  rewrite: the pair is *in* the set; what *exists* is the second component.
  $d \in \mathcal{D}(A)$ says there is a $y$ with $\langle d, y\rangle \in A$.
- Status: T1 and T2 understood; the proof is still to be rewritten.

T4. **Direction $\supseteq$ is not written yet.** Expected: this was the
first part.
