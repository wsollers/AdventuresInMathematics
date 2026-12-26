# Algebra redesign notes

**Study checkpoint.** The whole-type natural addition tuple stores its law
of composition. The laws, translations, induced and quotient laws are in
[Aim/Algebra/Operations](../Aim/Algebra/Operations/OperationsAggregator.lean).
The general magma hierarchy is still a separate topic. The [two parked drafts](../Parked/README.md#algebra-study-drafts)
preserve earlier experiments for individual review.

The [indented review outline](algebra-redesign-outline.txt) collects the
design, the eight natural number stages and the choices still open.

Running discussion for [ALG-010](../TODO.md#alg-010--declare-algebraic-structures-as-tuples).
A law on a subset is a law on its elements. How a tuple names such a carrier remains open.

## 1. What goes in the tuple?

Keep the specified elements and operations in the tuple. State the laws
they satisfy as certificates. Derive translations and graphs from those
operations so that a change of representation cannot change their values.

| Stage | Structure | Data | What we establish |
| --- | --- | --- | --- |
| 1 | Bare set | $E$ | A carrier, possibly empty |
| 2 | Pointed set | $(E,0)$ | $0\in E$ |
| 3 | Additive magma | $(E,+)$ | Addition is an internal law |
| 4 | Additive unital magma | $(E,0,+)$ | $0$ is a two-sided identity |
| 5 | Additive commutative monoid | $(E,0,+)$ | Associativity and commutativity as well |
| 6 | Multiplicative magma | $(E,\cdot)$ | Multiplication is an internal law |
| 7 | Multiplicative commutative monoid | $(E,1,\cdot)$ | Identity, associativity and commutativity |
| 8 | Commutative semiring | $(E,0,1,+,\cdot)$ | Both monoids, distributivity and absorption by $0$ for multiplication |

Stages 2 and 3 share a carrier. Together they give a pointed magma.
The identity certificate gives stage 4. Stages 3–5 and 6–7 are parallel
developments. Cancellation is an additional question for either operation.

### Agreed declaration style

Use a tuple to declare the mathematical data. For the whole type of natural
numbers the chosen form is

```lean
def naturalAdditiveMonoid
    (N : Type u) [NaturalNumberAddition N] :
    PointedMagmaData :=
  PointedMagmaData.ofTuple ⟨N, 0, (· + ·)⟩
```

The first entry determines the types of the other two. The constructor
accepts a distinguished element and a curried binary operation on that
carrier. Identity and associativity are separate certificates for the same
data. Commutativity is a further certificate.

Use `ofTuple` and `toTuple` to assemble and recover the mathematical entries.
Use `ofLean` and `toLean` for native functions on whole types. The operation
constructor handles conversion between curried application and the mapping
on pairs. Supplying a Lean operation should preserve evaluation directly.
For a general graph, recovery of an evaluator can require choice.

[PointedMagmaData](../Aim/Algebra/Structures/PointedMagmaData.lean) stores
the law `M.op`. It is one structure for a pointed magma, a unital magma and a
monoid, told apart by the certificates `M.IsUnital` and `M.IsMonoid`. `M.mapping` is Bourbaki's mapping on pairs, computed from it on the
universal sets of `N × N` and `N`. `M.toTuple` recovers the entries. The [natural addition tuple](../Aim/NumberSystems/NaturalNumbers/Satisfies/AddCancelCommMonoid.lean)
has the original zero and addition by definitional equality. The statement
`naturalAdditiveMonoid_isMonoid N` asks for associativity and the two identity
laws, using the existing additive certificate. Its proof is an exercise.
The [multiplication tuple](../Aim/NumberSystems/NaturalNumbers/Satisfies/CommMonoid.lean)
`naturalMultiplicativeMonoid N` is declared in the same way, with `1` and `·`,
and `naturalMultiplicativeMonoid_isMonoid N` is its exercise.

### Specified subsets

An internal law $\star:E\times E\to E$ can be studied independently.
A magma pairs it with its carrier. For a subset $S$ of an ambient type $X$,
the inputs and outputs of a translation on $S$ must belong to $S$.
The existing [BareSet](../Aim/Algebra/Structures/BareSet.lean) exposes
`S.Elements`, and the law is `LawOfComposition S.Elements`. An ambient
operation with a proof that $S$ is stable restricts to it, as
`op.inducedLaw S`. Values outside $S$ do not enter the result.

## 2. Fix one argument

For any magma $(E,\star)$ and each $a\in E$, form two functions $E\to E$.

$$
L_a(x)=a\star x,\qquad R_a(x)=x\star a.
$$

Left and right name the position of the **fixed** element. No identity,
associativity or commutativity is assumed. The opposite law
$x\star^{\mathrm{op}}y=y\star x$ exchanges the two translations.

With the parked [curried law](../Parked/LawOfComposition.patch),
the Lean expressions are `op a` and `fun x => op x a`. Both are ordinary
[functions](relations-functions-maps.md#interface-contract-and-certificates).
Their graphs are available whenever needed. If $G$ is the graph of the
law, then $(x,y)$ belongs to the graph of $L_a$ exactly when
$((a,x),y)\in G$. For $R_a$ take $((x,a),y)\in G$.

Currying the law $E\times E\to E$ gives the whole family $a\mapsto L_a$,
of type $E\to E^E$. Lean's `op` already has this curried form. Partial
application at $a$ yields the single total function `op a`. Currying the
opposite law gives $a\mapsto R_a$. Here $E^E$ contains all self-maps of
the underlying set, including those that fail to preserve the magma law.

| Question about $a$ | Answer in terms of translations |
| --- | --- |
| Is it a left or right identity? | $L_a=\mathrm{id}_E$ or $R_a=\mathrm{id}_E$, respectively |
| Is it left or right absorbing? | $L_a$ or $R_a$ is constant with value $a$, respectively |
| Is it left or right cancellable? | $L_a$ or $R_a$ is injective, respectively |
| Is it idempotent? | $L_a(a)=a$ |
| Does it commute with every element? | $L_a=R_a$ |
| Does it have a right inverse relative to $e$? | $e$ lies in the image of $L_a$ |
| Does it have a left inverse relative to $e$? | $e$ lies in the image of $R_a$ |

For a two-sided inverse the **same** $b$ must satisfy $L_a(b)=R_a(b)=e$.
In a monoid such a $b$ gives inverse functions $L_b=L_a^{-1}$ and
$R_b=R_a^{-1}$. Regrouping the products in this argument uses associativity.

### Decision on cancellation

Follow Bourbaki, Chapter I, §2, no. 2, Definition 5. Define left and
right cancellability of an element by injectivity of its respective
translation. The English edition also calls such elements *regular*.
Use *cancellable* for an element and *cancellative* for a law in these notes.

$$
\operatorname{IsLeftCancellable}(\star,a)
\;:=\;\operatorname{Injective}(L_a).
$$

Provide the following characterization as a theorem, with the analogous
theorem for $R_a$. This lets arithmetic proofs cancel a common term
directly, while function proofs can use injectivity.

$$
\operatorname{IsLeftCancellable}(\star,a)
\iff \forall x,y\in E,\quad a\star x=a\star y\implies x=y.
$$

An element is cancellable when both sides hold. A law is left
cancellative when every element is left cancellable, and similarly
on the right. No identity or associativity is needed.

The equation $a\star x=b$
has at most one solution for each $b$ precisely when $L_a$ is injective.
Surjectivity gives existence for each $b$. Bijectivity gives unique
solvability. On $\mathbb N$, adding $1$ is injective and misses $0$.

### Which predicates belong to which data?

The opposite law takes a law to another law. A translation takes a law
and an element to a self-map. A predicate takes its arguments to a
proposition. A certificate proves that proposition for the specified data.

The quantifier depends on the property. For example, having an identity
means $\exists e\in E,\ \operatorname{IsIdentity}(\star,e)$. Naming $e$ in
the tuple lets us state and prove the identity laws about that particular
element. Likewise, invertibility of $a$ relative to an identity asserts
the existence of an inverse. A specified unary inverse operation is data.

An element predicate can define a subset by comprehension without changing
the original carrier. Under multiplication on $\mathbb N$ the cancellable
elements are precisely the nonzero naturals. Restricting multiplication
to that subset is a separate construction and requires closure.

### Reversing a translation

The opposite law swaps the two inputs of a binary operation. The
[converse of a function](../Parked/FunctionsTranslationsConverse.patch)
reverses its graph. For a translation $L_a$ the pair $(b,x)$ belongs
to its converse exactly when $a\star x=b$. Thus the converse records
all solutions, including the possibility of no solution for some $b$.

In Lean, `f.converse` is `f.graph.inverse`. Its image of a set $B$ is
`f.preimage B`. Injectivity makes the converse single-valued, surjectivity
makes it total, and bijectivity supplies both certificates for
`f.converse.toGraphFunction`. For a unit $a$ in a monoid, the converse
of the graph of $L_a$ is the graph of $L_{a^{-1}}$.

## 3. Which map is the homomorphism?

An individual $L_a$ is a self-map of $E$. Whether it preserves $\star$
is a separate question. On $(\mathbb N,+)$ let $s=L_1$. Then
$s(2+3)=6$ while $s(2)+s(3)=7$. Successor fails to preserve addition.

Now let $a$ vary. Write $E^E$ for **all** functions $E\to E$ and use
composition as their operation. Associativity of $\star$ gives

$$
L_{a\star b}=L_a\circ L_b,\qquad
R_{a\star b}=R_b\circ R_a.
$$

Indeed, $(L_a\circ L_b)(x)=a\star(b\star x)=(a\star b)\star x$.
On the right, $(R_b\circ R_a)(x)=(x\star a)\star b=x\star(a\star b)$.
Either family of identities, required for every $a,b$, also implies
associativity by evaluation at $x$.

Thus $a\mapsto L_a$ is a homomorphism into $(E^E,\circ)$ and
$a\mapsto R_a$ is a homomorphism into its opposite. A further way to
recognize associativity is that every left translation commutes with every
right translation, $L_a\circ R_b=R_b\circ L_a$.

If $e$ is a two-sided identity, evaluation at $e$ recovers the parameter
since $L_a(e)=a=R_a(e)$. Both assignments are then injective, even when
some individual translations are constant. For multiplication on
$\mathbb N$, $L_0$ is constant and $L_a(1)=a$ still distinguishes all $a$.

## 4. Maps between magmas

For $(E,\star)$ and $(F,\diamond)$, a function $f:E\to F$ preserves the
operations when $f(x\star y)=f(x)\diamond f(y)$ for every $x,y$.
Keep both operations explicit, even when the two carriers coincide.

| Term | Condition |
| --- | --- |
| Homomorphism or morphism | Preserves the operation |
| Endomorphism | Homomorphism from a magma to itself |
| Isomorphism | Bijective homomorphism |
| Automorphism | Bijective endomorphism |
| Antihomomorphism | $f(x\star y)=f(y)\diamond f(x)$, equivalently a homomorphism to the opposite magma |
| Unital homomorphism | Homomorphism between unital magmas with $f(e_E)=e_F$ |

Identity maps and composites preserve the operation. The inverse of a
bijective homomorphism preserves it too, by taking preimages of both
arguments in the preservation equation. For unital magmas, preservation
of the distinguished identity needs attention. The constant zero map on
$(\mathbb N,\cdot)$ preserves multiplication and sends $1$ to $0$.

### The translation test

Let $L',R'$ denote translations in the target. Each of the following
equations, for every $a\in E$, is equivalent to $f$ being a homomorphism.

$$
f\circ L_a=L'_{f(a)}\circ f,\qquad
f\circ R_a=R'_{f(a)}\circ f.
$$

Evaluate the first equation at $x$. Both sides say exactly what must
happen to $a\star x$. An antihomomorphism exchanges left and right on the
target side. A bijective homomorphism gives $L'_{f(a)}=f\circ L_a\circ f^{-1}$,
and likewise for right translations.

### Where addition and multiplication meet

On $\mathbb N$ let $s(x)=1+x$ and $d(x)=2\cdot x$. Multiplication by $2$
is a translation for multiplication and an endomorphism for addition by
distributivity. The translation test for addition gives

$$
d\circ s=L^{+}_{2}\circ d=s\circ s\circ d.
$$

Doubling after one successor step equals taking two successor steps after
doubling. More generally, left distributivity says precisely that each
multiplicative left translation preserves addition. Absorption $a\cdot 0=0$
says that it preserves the additive identity as well. The right-hand laws
have the corresponding interpretation.

## 5. From the inverse relation to inversion

### Unital magma

Fix $(E,e,\star)$ with a certificate that $e$ is a two-sided identity.
For $a,b\in E$, a left inverse satisfies $R_a(b)=e$ and a right inverse
satisfies $L_a(b)=e$. Put the two equations together to obtain a relation

$$
I=\{(a,b)\in E\times E\mid b\star a=e\ \land\ a\star b=e\}.
$$

The domain of $I$ is the set of invertible elements. The relation is
symmetric, so its range equals its domain. A unital homomorphism carries
each pair in $I$ to a pair in the corresponding target relation. This
already follows by applying the map to the two equations.

**Why wait for a uniqueness theorem?** Give $\{e,a,b\}$ identity $e$
and let every product of two members of $\{a,b\}$ equal $e$. Every
element has an inverse, yet $a$ has both $a$ and $b$ as inverses.
Here $L_a(a)=L_a(b)=e$ and $(a\star a)\star b=b$ while
$a\star(a\star b)=a$. The inverse relation is total but fails to be
single-valued. This example is a test for our proposed definitions.

### Monoid

Associativity makes any left inverse $b$ and right inverse $c$ of the
same element $a$ equal, since $b=b\star(a\star c)=(b\star a)\star c=c$.
Thus $I$ is single-valued. The following tests now hold.

| Property of $a$ | Equivalent translation test |
| --- | --- |
| Has a left inverse | $R_a$ is surjective |
| Has a right inverse | $L_a$ is surjective |
| Is invertible | $L_a$ is bijective |
| Is invertible | $R_a$ is bijective |

For example, surjectivity of $L_a$ gives $b$ with $a\star b=e$.
Then $L_a(b\star a)=a=L_a(e)$, so injectivity gives $b\star a=e$.
Conversely, if $b$ is an inverse, $L_b$ and $R_b$ invert $L_a$ and
$R_a$ respectively. Either translation alone therefore suffices.

**Parked** in [the translation draft](../Parked/FunctionsTranslationsConverse.patch)
as `BinaryOperation.isInvertible_of_bijective_leftTranslation` and
`BinaryOperation.isInvertible_of_bijective_rightTranslation`.
Each uses associativity, a two-sided identity and bijectivity of one
translation. The definitions use the same witness for both equations.
The parked operation tests
apply the results to multiplicative and additive monoids.

### Units and groups

Write $U(E)=\operatorname{dom} I$. Restrict both ends of $I$ to $U(E)$.
This gives a total single-valued graph on the units. The graph is
symmetric, hence its function is involutive. The product of two units
is a unit with inverse $(a\star b)^{-1}=b^{-1}\star a^{-1}$. Thus the
units form a group and inversion is an isomorphism to its opposite.

For a group $U(E)=E$. The [parked function interface](../Parked/FunctionsTranslationsConverse.patch)
can recover inversion from the graph on the entire carrier. Conversely,
a supplied inverse operation with the two certificates has precisely
that graph by uniqueness. In [Aim's current group classes](../Aim/Algebra/Structures/Group.lean)
the operation is supplied explicitly. Recovering a function from existence
proofs via classical choice is noncomputable in Lean.

## 6. Open design questions

- Should we support both the monoid tuple with an invertibility certificate
  and the group tuple with an explicit inverse, relating them by uniqueness?

- How should we expose the same law on a type and on a specified subset
  while keeping ordinary application convenient?
- Should preservation first be a predicate on an existing function,
  with a bundled morphism available when we want to compose certified maps?

## Reading

Bourbaki, [*Algebra I*, English edition of 1974](../Aim/Algebra/READINGS.MD#abstract-algebra-and-algebraic-structures),
Chapter I. The references below distinguish the book's definitions from
the proposed Lean design and the examples above.

- [§1, no. 1, pp. 1–2](https://math.mit.edu/~hrm/palestine/bourbaki-algebra-1i.pdf#page=12)
  gives the internal law, opposite law, isomorphisms and Definition 3 on morphisms.
- [§2, no. 1, pp. 12–13](https://math.mit.edu/~hrm/palestine/bourbaki-algebra-1i.pdf#page=17)
  distinguishes unital homomorphisms and monoid homomorphisms.
- [§2, no. 2, pp. 14–15](https://math.mit.edu/~hrm/palestine/bourbaki-algebra-1i.pdf#page=18)
  gives translations in Definition 4, the composition formulas in
  Proposition 1 and cancellation in Definition 5. Bourbaki writes
  $\gamma_a,\delta_a$ where these notes use $L_a,R_a$.
- [§2, no. 3, pp. 15–17](https://math.mit.edu/~hrm/palestine/bourbaki-algebra-1i.pdf#page=19)
  gives inverse pairs in Definition 6, the translation tests and uniqueness
  in Proposition 3 and its remark, and the reversed product in Proposition 4.
