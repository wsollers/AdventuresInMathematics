"""Bounds and extrema cards: Aim/OrderTheory/Bounds/Bounds.lean and Completeness.lean."""
B = 'Aim/OrderTheory/Bounds/Bounds.lean'
C = 'Aim/OrderTheory/Bounds/Completeness.lean'
PLANNED = 'A standard fact. It is planned under BND-001 and is not yet a Lean declaration of the project.'


def build(group, rows):
    group('bounds', 'bounds-definitions', 'Bounds, extrema, suprema and infima')
    rows(r'''
upper-bound | Define: $a$ is an upper bound of $S$. | $\forall x\in S,\ x\le a$. | IsUpperBound
lower-bound | Define: $a$ is a lower bound of $S$. | $\forall x\in S,\ a\le x$. | IsLowerBound
upper-bounds-set | Define the set $\mathrm{upperBounds}\ S$. | $\{b\mid b\text{ is an upper bound of }S\}$. The set of lower bounds is defined the same way. | upperBounds
bdd-above | Define: $S$ is bounded above. | $S$ has at least one upper bound. | BddAbove | The readable name is BoundedAbove.
bdd-below | Define: $S$ is bounded below. | $S$ has at least one lower bound. | BddBelow | The readable name is BoundedBelow.
bounded | Define: $S$ is bounded, in an order. | $S$ is bounded above and bounded below. | Bounded
greatest | Define the greatest element (maximum) of $S$. | An element $a$ with $a\in S$ that is an upper bound of $S$. | IsGreatest | The readable name is IsMaximum.
least | Define the least element (minimum) of $S$. | An element $a$ with $a\in S$ that is a lower bound of $S$. | IsLeast | The readable name is IsMinimum.
lub | Define the least upper bound (supremum) of $S$. | The least element of the set of upper bounds of $S$. | IsLUB | The readable name is IsLeastUpperBound.
lub-unfolded | Unfold "$a$ is the supremum of $S$" into two conditions. | $a$ is an upper bound of $S$: $\forall x\in S,\ x\le a$. And $a\le b$ for every upper bound $b$ of $S$. | IsLUB
glb | Define the greatest lower bound (infimum) of $S$. | The greatest element of the set of lower bounds of $S$. | IsGLB | The readable name is IsGreatestLowerBound.
glb-unfolded | Unfold "$a$ is the infimum of $S$" into two conditions. | $a$ is a lower bound of $S$: $\forall x\in S,\ a\le x$. And $b\le a$ for every lower bound $b$ of $S$. | IsGLB
maximal | Define a maximal element of $S$. | An element $a\in S$ with nothing else of $S$ above it: $\forall x\in S,\ a\le x\Rightarrow a=x$. | IsMaximal | Davey and Priestley, 1.23.
minimal | Define a minimal element of $S$. | An element $a\in S$ with nothing else of $S$ below it: $\forall x\in S,\ x\le a\Rightarrow a=x$. | IsMinimal
c:greatest-vs-maximal | How does a greatest element differ from a maximal element? | A greatest element is above every element of $S$. A maximal element only has nothing of $S$ above it. A set has at most one greatest element, and can have several maximal elements or none.
c:which-must-belong | Which of these must belong to $S$: an upper bound, a supremum, a greatest element, a maximal element? | The greatest element and a maximal element. An upper bound and a supremum need not.
n:majorant | What are a majorant and a minorant? | Dieudonné's words for an upper bound and a lower bound. | IsMajorant
c:laws-needed | Which laws of order do the definitions of bounds assume? | None. They use only $\le$. A theorem that needs a law says which one, so the same theorems serve the real numbers under $\le$ and sets under inclusion.
c:duality | What does turning the order round exchange? | Upper bounds with lower bounds, greatest with least, supremum with infimum, and maximal with minimal. A theorem about the lower side is the theorem about the upper side read in the dual order.
''', B)

    group('bounds', 'bounds-theorems', 'How bounds, suprema and maxima relate')
    rows(r'''
strength-order | Order by strength: bounded above, has a supremum, has a maximum. | Maximum implies supremum implies bounded above. Neither arrow reverses in general. | IsGreatest.isLUB | The second arrow is IsLUB.bddAbove.
greatest-is-lub | If $a$ is the greatest element of $S$, what is the supremum of $S$? | $a$. | IsGreatest.isLUB
lub-in-set | If $a$ is the supremum of $S$ and $a\in S$, what is $a$? | The greatest element of $S$. | IsLUB.isGreatest_of_mem
lub-is-upper-bound | Is a supremum of $S$ an upper bound of $S$? | Yes. | IsLUB.mem_upperBounds
lub-le-upper-bound | How does a supremum of $S$ compare with an arbitrary upper bound $b$ of $S$? | The supremum is at most $b$. | IsLUB.le_of_mem_upperBounds
least-is-glb | If $a$ is the least element of $S$, what is the infimum of $S$? | $a$. | IsLeast.isGLB
glb-in-set | If $a$ is the infimum of $S$ and $a\in S$, what is $a$? | The least element of $S$. | IsGLB.isLeast_of_mem
glb-ge-lower-bound | How does an infimum of $S$ compare with an arbitrary lower bound $b$ of $S$? | $b$ is at most the infimum. | IsGLB.ge_of_mem_lowerBounds
unique-greatest | How many greatest elements can a set have, and which law of order is used? | At most one, by antisymmetry. The same holds for least elements. | IsGreatest.unique | The lower form is IsLeast.unique.
unique-lub | How many suprema can a set have? | At most one, in an antisymmetric order. A supremum is a least element, of the set of upper bounds. | IsLUB.unique | The lower form is IsGLB.unique.
greatest-is-maximal | Is a greatest element maximal? | Yes, in an antisymmetric order. A least element is minimal. | IsGreatest.isMaximal | The lower form is IsLeast.isMinimal.
only-maximal | If $S$ has a greatest element, how many maximal elements does it have? | One: the greatest element is the only maximal element. | IsMaximal.eq_of_isGreatest | The lower form is IsMinimal.eq_of_isLeast.
mem-upper-bounds | When does $a$ belong to $\mathrm{upperBounds}\ S$? | Exactly when $a$ is an upper bound of $S$. | mem_upperBounds_iff | The lower form is mem_lowerBounds_iff.
ex:sup-no-max | Give a set of real numbers with a supremum and no maximum. | The open interval $(0,1)$: its supremum is $1$, which is not an element.
ex:bounded-no-sup | Give a set that is bounded above and has no supremum in its order. | $\{x\in\mathbb{Q}\mid x^2<2\}$ in the rational numbers.
ex:two-maximal | Give a set with two maximal elements and no greatest element. | The collection $\{\{a\},\{b\}\}$ under inclusion, with $a\ne b$.
c:bounds-of-empty | What are the upper bounds of the empty set? | Every element: the condition $\forall x\in\varnothing,\ x\le a$ holds for every $a$. So a supremum of $\varnothing$ is a least element of the whole order.
''', B)
    rows(r'''
c:subset-bounds | If $S\subseteq T$, how do the sets of upper bounds compare? | Every upper bound of $T$ is an upper bound of $S$. So if both have suprema, $\sup S\le\sup T$. | - | ''' + PLANNED + r'''
c:union-bounds | When is $a$ an upper bound of $S\cup T$? | Exactly when $a$ is an upper bound of $S$ and of $T$. | - | ''' + PLANNED + r'''
''', B)

    group('bounds', 'bounds-completeness', 'Completeness, approximation and density')
    rows(r'''
d:lub-property | State the least-upper-bound property of an order. | Every nonempty set that is bounded above has a least upper bound. | IsOrderComplete
h:lub-property-hypotheses | Why does the least-upper-bound property ask that the set be nonempty and bounded above? | A set with no upper bound has no least one. A supremum of the empty set would be a least element of the whole order, which the real numbers do not have. | IsOrderComplete
glb-from-lub | What does the least-upper-bound property give for sets that are bounded below? | Every nonempty set that is bounded below has a greatest lower bound. | exists_isGLB | A theorem and not an axiom: apply the least-upper-bound property to the set of lower bounds.
approximation | State the approximation property of a supremum. | If $a$ is the supremum of $S$ and $b<a$, then some $x\in S$ has $b<x$. Nothing smaller than the supremum is an upper bound. | exists_mem_gt_of_lt_isLUB
h:approximation-needs | What does the approximation property of a supremum need from the order? | A total order. It does not need completeness: it holds for every supremum, however it was obtained. | exists_mem_gt_of_lt_isLUB
dense | Define a densely ordered type. | Strictly between any two elements there is a third: $a<b\Rightarrow\exists c,\ a<c<b$. | DenselyOrdered
ex:complete-vs-dense | Give an order that is complete and not dense, and one that is dense and not complete. | The integers: complete, with nothing between $0$ and $1$. The rational numbers: dense, and $\{x\mid x^2<2\}$ has no supremum.
''', C)
    rows(r'''
c:epsilon-form | State the $\varepsilon$ form of "$a$ is the supremum of $S$" in an ordered field. | $a$ is an upper bound of $S$, and for every $\varepsilon>0$ some $x\in S$ has $a-\varepsilon<x$. | - | ''' + PLANNED + r'''
''', C)
