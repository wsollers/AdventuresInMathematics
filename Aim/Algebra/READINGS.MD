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
