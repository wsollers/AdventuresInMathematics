# Algebra reading guide

## Jeremy Gray

Jeremy Gray, [*A History of Abstract Algebra: From Algebraic Equations to
Modern Algebra*](https://doi.org/10.1007/978-3-319-94773-0), Springer
Undergraduate Mathematics Series, 2018. Electronic ISBN 978-3-319-94773-0.

Librarian lists the book under `General/History of Mathematics/A history of
Abstract Algebra - Gray.pdf`. The title and edition were checked on PDF
pages 4–5. The four passages in this guide and the
[number theory guide](../NumberTheory/READINGS.MD) were checked against
the same copy. Line numbers refer to Librarian's indexed text.

### Lemma 1.1

**Chapter 1, Simple Quadratic Forms, §1.2, Sums of Squares.**
Printed p. 2, PDF p. 26, line 12.

If two numbers are each a sum of two squares, their product is also a
sum of two squares.

Start with [`sum_two_squares_mul`](Theorems/Identities/SumsOfSquares.lean).
The exercise asks for the two new terms. It is stated for any
[commutative ring](Structures/Ring.lean), with each square written as
`x * x`. The proof is open.

For practice with abstract algebra, keep track of which ring laws you use.
Then compare the product question with [Gray’s quotient
question](../NumberTheory/READINGS.MD#lemma-12). Where does arithmetic
enter the argument?

The [identities folder](Theorems/Identities/) also has places for
squares, cubes, factorization and binomial identities.

### Further reading

- P. M. Cohn, [*Introduction to Ring Theory*](https://doi.org/10.1007/978-1-4471-0475-9),
  Springer, 2000. Read p. 4 for semigroups and monoids. When you reach
  the integers, read §1.1, pp. 7–16, and revisit Gray’s Lemma 1.1.
  Which step in your identity uses an additive inverse?
- Harry Pollard, [*The Theory of Algebraic Numbers*](https://catalog.library.tamu.edu/Record/in00000130003/Details),
  Carus Mathematical Monographs 9, Mathematical Association of America,
  1950. Follow Gray’s divisibility questions into the arithmetic of
  algebraic integers. The [second edition](https://www.cambridge.org/core/books/theory-of-algebraic-numbers/94914D52C64D935E66B58D92272748F5)
  is by Pollard and Harold G. Diamond.

## Abstract algebra and algebraic structures

Nicolas Bourbaki, *Algebra I: Chapters 1–3*, Elements of Mathematics.
Hermann and Addison-Wesley, Paris and Reading, Massachusetts, 1974.
English edition. ISBN 0-201-00639-1.
[BibTeX](../../all-repos.bib) key `Bourbaki1974AlgebraI`.

For Chapter 1, compare the definitions of [semigroup and monoid](Structures/Monoid.lean)
with that of a [group](Structures/Group.lean). Which axiom does each step add?

## Algebra of the natural numbers

Read Kolja Knauer and Ulrich Knauer,
[*Discrete and Algebraic Structures: A Concise Introduction*](https://doi.org/10.1007/978-3-662-70563-6)
(Springer, 2025), alongside [Landau, Chapter I](../NumberSystems/READINGS.MD).
The sections below were checked in the library copy,
`Discrete Mathematics/Discrete Mathematics/Discrete and Algebraic Structures - Knauer.pdf`.
Page numbers are printed ones. Here $\mathbb N$ includes zero.

1. **Start with one operation.** Read §3.1, pp. 47–51, for arithmetic
   from the Peano axioms. Then read §7.2, pp. 145–148. A set with a
   binary operation is a *magma* (the authors also say *groupoid*).
   Associativity makes it a *semigroup*. A two-sided identity makes
   that semigroup a *monoid*. Compare the [Lean definitions](Structures/Monoid.lean)
   with Example 7.7(1) and Theorem 7.8 on uniqueness of identities and
   absorbing elements.
2. **Compare the two monoids.** Under addition, $\mathbb N$ is a
   [cancellative commutative monoid](../NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
   with identity $0$. Under multiplication it is a commutative monoid
   with identity $1$ and absorbing element $0$. Why does cancelling
   a common factor require it to be nonzero? Try Exercise 7.13 (p. 152)
   just for these operations.
3. **Put the operations together.** Read §8.1, pp. 167–169, through
   Example 8.3(3). Match the two distributive laws and absorption by
   zero in [natural-number multiplication](../NumberSystems/NaturalNumbers/Theorems/Multiplication.lean)
   to [`CommSemiring`](Structures/Semiring.lean). The book distinguishes
   semirings with identity. Aim requires a multiplicative identity.
   Try Exercises 3.5–3.7 (p. 51) on commutativity, distributivity and
   compatibility with order.

For a short review, read Marcelo Fiore’s
[*Discrete Mathematics for Computer Science*](https://www.cl.cam.ac.uk/teaching/1314/DiscMath/DiscMathHandout1.pdf#page=38),
Cambridge, 2013–14, slides 149–156. Before moving to $\mathbb Z$, ask
which axiom of a ring fails when you try to solve $1+x=0$ in $\mathbb N$.
