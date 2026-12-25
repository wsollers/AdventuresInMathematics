# Number theory reading guide

Jeremy Gray, [*A History of Abstract Algebra: From Algebraic Equations to
Modern Algebra*](../Algebra/READINGS.MD#jeremy-gray), Springer, 2018.
Start with [Lemma 1.1](../Algebra/READINGS.MD#lemma-11) for the product
of two sums of two squares. The three problems below can be started on
paper now. Their Lean statements will need integer arithmetic and
coprimality. All four belong to [GRAY-001](../../TODO.md#gray-001--four-exercises-from-jeremy-gray).

For [further reading after Gray](../Algebra/READINGS.MD#further-reading),
see P. M. Cohn’s *Introduction to Ring Theory* and Harry Pollard’s
*The Theory of Algebraic Numbers*.

## Lemma 1.2

**Chapter 1, Simple Quadratic Forms, §1.2, Sums of Squares.**
Printed p. 3, PDF p. 27, lines 28–31.

Let $N = a^2+b^2$ with $\gcd(a,b)=1$. If $q=x^2+y^2$ divides $N$,
find integers $c,d$ with $\gcd(c,d)=1$ and $N=q(c^2+d^2)$.

Gray's statement allows a general divisor. His proof uses primality of
$q$ at the first step. Keep the prime case and the general claim
distinct when working through the argument.

The file for this exercise is [Diophantine/SumsOfSquares.lean](Diophantine/SumsOfSquares.lean).
For background, see the existing [divisibility laws](../Algebra/Theorems/Divisibility.lean)
and the natural-number [coprimality](../NumberSystems/NaturalNumbers/Theorems/LowestTerms.lean)
and [GCD](../NumberSystems/NaturalNumbers/Theorems/GCD.lean) files.

## Binary quadratic forms

**Chapter 3, Lagrange’s Theory of Quadratic Forms, §3.2, The Beginnings
of a General Theory of Quadratic Forms.** Both exercises belong in
[QuadraticForms/Representation.lean](QuadraticForms/Representation.lean).

Use $Q(x,y)=ax^2+bxy+cy^2$ with integer coefficients and discriminant
$D=b^2-4ac$. When Gray writes the middle term as $2bxy$, the full
discriminant is $4(b^2-ac)$.

- A form **represents** $m$ if $Q(x,y)=m$ for some integers $x,y$.
- A **proper representation** requires $\gcd(x,y)=1$.
- A **primitive form** has relatively prime coefficients, taken together.
  With the full middle coefficient this means $\gcd(a,b,c)=1$.

### Lagrange’s switching theorem

Printed p. 28, PDF p. 50, lines 5–10.

Given $m\mid Q(x,y)$, show that some form $Q'$ of the same
discriminant properly represents $m$.
His printed statement requires only representation at the start, but
the proof takes $x,y$ coprime. For the exercise, require a proper
starting representation explicitly. Check the divisor and zero cases
when fixing the Lean statement.

### Lemma 3.1

Printed p. 29, PDF p. 51, lines 13–19.

Suppose $m$ is odd, $\gcd(m,D)=1$, and a primitive form of discriminant
$D$ properly represents $m$. Show that some integer $t$ satisfies
$t^2 \equiv D \pmod m$. This is a necessary condition.

The modular arithmetic belongs in [Congruences.lean](Elementary/Congruences.lean)
and [QuadraticResidues.lean](Elementary/QuadraticResidues.lean).
