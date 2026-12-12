"""Generate the order-theory cards: bounds, extrema, suprema, maximal elements, intervals.

Each card line is

    key | type | declaration | front | back

`declaration` is the Lean name the card is about, `-` for none, or
`File.lean::name` when the declaration is not in the topic's own file.
Statements only: no card gives the proof of a theorem that is a learner
exercise in the Lean sources.
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
LEAN = 'Aim/OrderTheory/'
DECLARES = r'\b(?:def|abbrev|class|theorem|lemma|proposition|corollary)\s+'
NOTE = ('Order-theory reference card. The statement follows the Lean source it links to; '
        'it is not a claim that the Lean proof is complete.')
TYPES = {'notation', 'definition', 'theorem', 'example', 'counterexample', 'concept'}
groups = []


def group(slug, title, lean, setting, text):
    stage = 300 + len(groups)
    cards = []
    for line in text.strip().splitlines():
        parts = line.split(' | ')
        assert len(parts) == 5, line
        key, kind, declaration, front, back = (part.strip() for part in parts)
        assert kind in TYPES, line
        source_file, name = lean, None
        if declaration != '-':
            source_file, _, name = declaration.rpartition('::')
            source_file = source_file or lean
        assert (REPO / LEAN / source_file).is_file(), source_file
        if name:
            # The card must name a declaration that the linked file really has.
            local = name[4:] if name.startswith('Set.') else name
            lean_text = (REPO / LEAN / source_file).read_text(encoding='utf-8')
            assert re.search(DECLARES + re.escape(local) + r'(?![\w.])', lean_text), (source_file, name)
        explanation = setting + (f' Lean name: {name}.' if name else '')
        cards.append(dict(
            id=f'aim.ordertheory.{slug}.{key}', type=kind, stage=stage,
            topic=title, difficulty='foundation', front=front, back=back,
            explanation=explanation,
            source={'note': NOTE, 'lean': LEAN + source_file, 'declaration': name},
            prerequisites=[], tags=['order-theory', slug]))
    groups.append(dict(slug=slug, title=title, stage=stage, cards=cards))


group('bounds', 'Upper and lower bounds', 'Bounds.lean',
      '$S$ and $T$ are sets of elements of a type with a relation $\\le$; $a$, $b$ and $x$ are elements. '
      'No law of order is assumed unless the card names it.', r'''
upper | definition | IsUpperBound | Define: $a$ is an upper bound of $S$. | $\forall x\in S,\ x\le a$. Every element of $S$ is at most $a$.
lower | definition | IsLowerBound | Define: $a$ is a lower bound of $S$. | $\forall x\in S,\ a\le x$. The element $a$ is at most every element of $S$.
member | concept | - | Must an upper bound of $S$ belong to $S$? | No. In $\mathbb R$, both $1$ and $2$ are upper bounds of $(0,1)$, and neither belongs to it.
not-unique | concept | - | If $a$ is an upper bound of $S$ and $a\le b$, is $b$ an upper bound of $S$? | Yes, when $\le$ is transitive: $x\le a$ and $a\le b$ give $x\le b$. So an upper bound is rarely the only one.
majorant | notation | IsMajorant | What are a majorant and a minorant of $S$? | Dieudonné's names. A majorant of $S$ is an upper bound of $S$, and a minorant of $S$ is a lower bound of $S$.
upper-set | definition | upperBounds | Define the set of upper bounds of $S$. | $\{b \mid \forall x\in S,\ x\le b\}$. In Lean it is written upperBounds S.
lower-set | definition | lowerBounds | Define the set of lower bounds of $S$. | $\{b \mid \forall x\in S,\ b\le x\}$. In Lean it is written lowerBounds S.
mem-upper | theorem | mem_upperBounds_iff | When does $a$ belong to the set of upper bounds of $S$? | Exactly when $a$ is an upper bound of $S$: a ∈ upperBounds S ↔ IsUpperBound S a.
mem-lower | theorem | mem_lowerBounds_iff | When does $a$ belong to the set of lower bounds of $S$? | Exactly when $a$ is a lower bound of $S$: a ∈ lowerBounds S ↔ IsLowerBound S a.
bdd-above | definition | BddAbove | Define: $S$ is bounded above. | $S$ has at least one upper bound: $\exists b,\ \forall x\in S,\ x\le b$. The Lean name is BddAbove, with readable name BoundedAbove.
bdd-below | definition | BddBelow | Define: $S$ is bounded below. | $S$ has at least one lower bound: $\exists b,\ \forall x\in S,\ b\le x$. The Lean name is BddBelow, with readable name BoundedBelow.
bounded | definition | Bounded | Define: $S$ is bounded. | $S$ is bounded above and bounded below.
quantifiers | concept | - | Bounded above means $\exists b,\ \forall x\in S,\ x\le b$. Why is $\forall x\in S,\ \exists b,\ x\le b$ not the same statement? | In the first, one $b$ serves every $x$. The second lets $b$ depend on $x$, and it holds for every set when $\le$ is reflexive: take $b=x$.
witness-above | theorem | bddAbove_of_mem_upperBounds | What does a single upper bound of $S$ show about $S$? | That $S$ is bounded above: a ∈ upperBounds S → BddAbove S.
witness-below | theorem | bddBelow_of_mem_lowerBounds | What does a single lower bound of $S$ show about $S$? | That $S$ is bounded below: a ∈ lowerBounds S → BddBelow S.
empty | example | - | Which elements are upper bounds of the empty set? | Every element. The condition $\forall x\in\varnothing,\ x\le a$ holds vacuously. For the same reason every element is a lower bound of $\varnothing$.
naturals | example | - | Is $\mathbb N$ bounded, as a set of natural numbers? | It is bounded below, since $0$ is a lower bound. It is not bounded above: for any $b$, the number $b+1$ is in $\mathbb N$ and $b+1\le b$ is false.
subset | concept | - | If $S\subseteq T$, how do the upper bounds of $S$ and of $T$ compare? | Every upper bound of $T$ is an upper bound of $S$. The smaller set has at least as many upper bounds.
laws | concept | - | Which laws of order do the definitions of bounds assume? | None. They need only a relation $\le$ on the type. A theorem that needs reflexivity, transitivity, antisymmetry or totality says so. The same definitions then serve numbers under $\le$ and sets under inclusion.
''')

group('extrema', 'Extrema: greatest and least elements', 'Bounds.lean',
      '$S$ is a set of elements of a type with a relation $\\le$; $a$, $b$ and $x$ are elements. '
      'No law of order is assumed unless the card names it.', r'''
greatest | definition | IsGreatest | Define: $a$ is the greatest element (maximum) of $S$. | $a\in S$ and $a$ is an upper bound of $S$: $a\in S\ \land\ \forall x\in S,\ x\le a$.
least | definition | IsLeast | Define: $a$ is the least element (minimum) of $S$. | $a\in S$ and $a$ is a lower bound of $S$: $a\in S\ \land\ \forall x\in S,\ a\le x$.
names | notation | IsMaximum | What are the readable Lean names for IsGreatest and IsLeast? | IsMaximum and IsMinimum. Each is an abbreviation, so a theorem about IsGreatest applies to IsMaximum.
versus-bound | concept | - | What is the one difference between the greatest element of $S$ and an upper bound of $S$? | Membership. Both are at least every element of $S$. The greatest element must also belong to $S$.
unique-greatest | theorem | IsGreatest.unique | How many greatest elements can a set have, and which law of order does the answer need? | At most one, when $\le$ is antisymmetric: IsGreatest S a → IsGreatest S b → a = b.
unique-least | theorem | IsLeast.unique | How many least elements can a set have, and which law of order does the answer need? | At most one, when $\le$ is antisymmetric: IsLeast S a → IsLeast S b → a = b.
open | example | - | In $\mathbb R$, does $(0,1)$ have a greatest or a least element? | Neither. For $x\in(0,1)$, the number $\frac{x+1}{2}$ is in $(0,1)$ and greater than $x$, and $\frac{x}{2}$ is in $(0,1)$ and less than $x$.
closed | example | - | In $\mathbb R$, what are the greatest and least elements of $[0,1]$? | $1$ and $0$. Each belongs to $[0,1]$ and bounds it.
empty | example | - | Does the empty set have a greatest element? | No. A greatest element must belong to the set. Every element is an upper bound of $\varnothing$, and none is a member.
singleton | example | - | What are the greatest and least elements of $\{a\}$? | Both are $a$, when $\le$ is reflexive.
naturals | example | - | Does $\mathbb N$ have a least element? A greatest element? | The least element is $0$. There is no greatest element, because $\mathbb N$ is not bounded above.
bounded-no-max | counterexample | - | Does every nonempty set that is bounded above have a greatest element? | No. In $\mathbb R$, the interval $(0,1)$ is nonempty and bounded above by $1$, and it has no greatest element.
pair | example | MinMax.lean::max_def | In a total order, what are the greatest and least elements of $\{a,b\}$? | $\max(a,b)$ and $\min(a,b)$. Here $\max(a,b)$ is $b$ when $a\le b$ and $a$ otherwise.
''')

group('sup-inf', 'Suprema and infima', 'Bounds.lean',
      '$S$ is a set of elements of a type with a relation $\\le$; $a$, $b$ and $x$ are elements. '
      'No law of order is assumed unless the card names it.', r'''
lub | definition | IsLUB | Define: $a$ is the least upper bound (supremum) of $S$. | $a$ is an upper bound of $S$, and $a\le b$ for every upper bound $b$ of $S$.
glb | definition | IsGLB | Define: $a$ is the greatest lower bound (infimum) of $S$. | $a$ is a lower bound of $S$, and $b\le a$ for every lower bound $b$ of $S$.
lub-lean | definition | IsLUB | How is IsLUB S a defined from the earlier definitions? | IsLUB S a := IsLeast (upperBounds S) a. The supremum of $S$ is the least element of the set of upper bounds of $S$.
glb-lean | definition | IsGLB | How is IsGLB S a defined from the earlier definitions? | IsGLB S a := IsGreatest (lowerBounds S) a. The infimum of $S$ is the greatest element of the set of lower bounds of $S$.
names | notation | IsLeastUpperBound | What are the readable Lean names for IsLUB and IsGLB? | IsLeastUpperBound and IsGreatestLowerBound. Each is an abbreviation for the short name.
relation | concept | IsLeastUpperBound | Why is $a=\sup S$ written as the relation IsLUB S a and not with a function $\sup$? | A set need not have a supremum, so there is no value to name until one is shown to exist. The relation says that $a$ is a least upper bound of $S$, and it can be stated for any set.
is-upper | theorem | IsLUB.mem_upperBounds | What does IsLUB S a say about $a$ and the elements of $S$? | $a$ is an upper bound of $S$: IsLUB S a → a ∈ upperBounds S.
is-least | theorem | IsLUB.le_of_mem_upperBounds | What does IsLUB S a say about $a$ and any upper bound $b$ of $S$? | $a\le b$: IsLUB S a → b ∈ upperBounds S → a ≤ b.
is-lower | theorem | IsGLB.mem_lowerBounds | What does IsGLB S a say about $a$ and the elements of $S$? | $a$ is a lower bound of $S$: IsGLB S a → a ∈ lowerBounds S.
is-greatest | theorem | IsGLB.ge_of_mem_lowerBounds | What does IsGLB S a say about $a$ and any lower bound $b$ of $S$? | $b\le a$: IsGLB S a → b ∈ lowerBounds S → b ≤ a.
lub-bdd | theorem | IsLUB.bddAbove | If $S$ has a least upper bound, is $S$ bounded above? | Yes: IsLUB S a → BddAbove S.
glb-bdd | theorem | IsGLB.bddBelow | If $S$ has a greatest lower bound, is $S$ bounded below? | Yes: IsGLB S a → BddBelow S.
max-sup | theorem | IsGreatest.isLUB | If $a$ is the greatest element of $S$, what is $a$ as a bound of $S$? | The least upper bound of $S$. A maximum is a supremum: IsGreatest S a → IsLUB S a.
sup-max | theorem | IsLUB.isGreatest_of_mem | When is the least upper bound $a$ of $S$ the greatest element of $S$? | Exactly when $a\in S$: IsLUB S a → a ∈ S → IsGreatest S a.
min-inf | theorem | IsLeast.isGLB | If $a$ is the least element of $S$, what is $a$ as a bound of $S$? | The greatest lower bound of $S$. A minimum is an infimum: IsLeast S a → IsGLB S a.
inf-min | theorem | IsGLB.isLeast_of_mem | When is the greatest lower bound $a$ of $S$ the least element of $S$? | Exactly when $a\in S$: IsGLB S a → a ∈ S → IsLeast S a.
unique-lub | theorem | IsLUB.unique | How many least upper bounds can a set have, and which law of order does the answer need? | At most one, when $\le$ is antisymmetric: IsLUB S a → IsLUB S b → a = b.
unique-glb | theorem | IsGLB.unique | How many greatest lower bounds can a set have, and which law of order does the answer need? | At most one, when $\le$ is antisymmetric: IsGLB S a → IsGLB S b → a = b.
strength | concept | - | Put in order of strength: is bounded above, has a greatest element, has a least upper bound. | Has a greatest element $\Rightarrow$ has a least upper bound $\Rightarrow$ is bounded above. Neither implication reverses in general.
sup-no-max | counterexample | - | Give a set that has a supremum and no greatest element. | In $\mathbb R$, the interval $(0,1)$. Its least upper bound is $1$, and $1\notin(0,1)$.
bdd-no-sup | counterexample | - | Give a nonempty set that is bounded above and has no least upper bound. | In $\mathbb Q$, the set $\{q\in\mathbb Q \mid q>0,\ q^2<2\}$. It is bounded above by $2$, and no rational number is its least upper bound.
empty | example | - | In $\mathbb R$, does the empty set have a least upper bound? | No. Every real number is an upper bound of $\varnothing$, and $\mathbb R$ has no least element.
approximation | theorem | Completeness.lean::exists_mem_gt_of_lt_isLUB | In a total order, let $a$ be the least upper bound of $S$ and let $b<a$. What follows? | Some element of $S$ is greater than $b$: $\exists x\in S,\ b<x$. Nothing smaller than the least upper bound is an upper bound.
epsilon | theorem | - | In an ordered field, state the approximation property of $a=\sup S$ with $\varepsilon$. | For every $\varepsilon>0$ there is $x\in S$ with $a-\varepsilon<x\le a$.
glb-exists | theorem | Completeness.lean::exists_isGLB | Suppose every nonempty set that is bounded above has a least upper bound. Which sets have a greatest lower bound? | Every nonempty set that is bounded below. This is a theorem about the least-upper-bound property and not a second axiom.
duality | concept | - | How is each lower-side statement obtained from the upper-side one? | Reverse the order. Upper bound becomes lower bound, greatest becomes least, supremum becomes infimum, and maximal becomes minimal.
''')

group('maximal-minimal', 'Maximal and minimal elements', 'Bounds.lean',
      '$S$ is a set of elements of a type with a relation $\\le$; $a$, $b$ and $x$ are elements. '
      'No law of order is assumed unless the card names it. Reading: Davey and Priestley, 1.23.', r'''
maximal | definition | IsMaximal | Define: $a$ is a maximal element of $S$. | $a\in S$, and no other element of $S$ is above it: $a\in S\ \land\ \forall x\in S,\ a\le x\to a=x$.
minimal | definition | IsMinimal | Define: $a$ is a minimal element of $S$. | $a\in S$, and no other element of $S$ is below it: $a\in S\ \land\ \forall x\in S,\ x\le a\to a=x$.
difference | concept | - | How does a maximal element of $S$ differ from the greatest element of $S$? | The greatest element is above every element of $S$. A maximal element only has no other element of $S$ above it, and it may be incomparable to some of them.
count | concept | - | How many maximal elements can a set have? How many greatest elements? | Several maximal elements, or none. At most one greatest element, when $\le$ is antisymmetric.
greatest-maximal | theorem | IsGreatest.isMaximal | Is a greatest element a maximal element? Which law of order is needed? | Yes, when $\le$ is antisymmetric: IsGreatest S a → IsMaximal S a. The converse fails in general.
least-minimal | theorem | IsLeast.isMinimal | Is a least element a minimal element? Which law of order is needed? | Yes, when $\le$ is antisymmetric: IsLeast S a → IsMinimal S a. The converse fails in general.
only-maximal | theorem | IsMaximal.eq_of_isGreatest | $S$ has a greatest element $a$, and $b$ is a maximal element of $S$. How are $a$ and $b$ related? | $b=a$. A greatest element is the only maximal element: IsMaximal S b → IsGreatest S a → b = a. No law of order is needed.
only-minimal | theorem | IsMinimal.eq_of_isLeast | $S$ has a least element $a$, and $b$ is a minimal element of $S$. How are $a$ and $b$ related? | $b=a$. A least element is the only minimal element: IsMinimal S b → IsLeast S a → b = a. No law of order is needed.
divisibility | counterexample | - | Order $S=\{2,3,4\}$ by divisibility. Find the maximal, minimal, greatest and least elements. | Maximal: $3$ and $4$. Minimal: $2$ and $3$. There is no greatest and no least element, because $3$ is incomparable to $2$ and to $4$.
inclusion | example | - | Order the collection $C=\{\{1\},\{2\},\{1,2\},\{3\}\}$ by inclusion. Which elements are maximal? Is there a greatest? | $\{1,2\}$ and $\{3\}$ are maximal. There is no greatest element, since neither contains the other.
none | example | - | Give a nonempty set with no maximal element. | $\mathbb N$ under $\le$: each $n$ has $n+1$ above it. In $\mathbb R$, the interval $(0,1)$ is another.
chain | theorem | Chains.lean::IsChain.isGreatest_of_isMaximal | For which sets is a maximal element always the greatest element? | For chains, the sets in which every two elements are comparable: IsChain S → IsMaximal S a → IsGreatest S a.
chain-iff | theorem | Chains.lean::IsChain.isMaximal_iff_isGreatest | In a chain, how are maximal and greatest related? | They are the same, when $\le$ is antisymmetric: IsChain S → (IsMaximal S a ↔ IsGreatest S a). Likewise minimal and least.
total | concept | Chains.lean::isChain_of_total | In a totally ordered type, is there a difference between maximal and greatest? | No. Every set is a chain, so a maximal element of a set is its greatest element. The difference appears only when the order is not total.
''')

group('intervals', 'Intervals', 'Intervals.lean',
      'Intervals are sets of elements of a type with $\\le$, $<$ or both; $a$, $b$, $c$, $d$ and $x$ are elements. '
      'The interval names live in the namespace Set.', r'''
icc | definition | Set.Icc | Define the closed interval $[a,b]$ as a set. | $\{x \mid a\le x\ \land\ x\le b\}$. In Lean it is Icc a b.
ico | definition | Set.Ico | Define the interval $[a,b)$ as a set. | $\{x \mid a\le x\ \land\ x<b\}$. In Lean it is Ico a b.
ioc | definition | Set.Ioc | Define the interval $(a,b]$ as a set. | $\{x \mid a<x\ \land\ x\le b\}$. In Lean it is Ioc a b.
ioo | definition | Set.Ioo | Define the open interval $(a,b)$ as a set. | $\{x \mid a<x\ \land\ x<b\}$. In Lean it is Ioo a b.
ici | definition | Set.Ici | Define the closed upper ray $[a,\infty)$ as a set. | $\{x \mid a\le x\}$. In Lean it is Ici a.
ioi | definition | Set.Ioi | Define the open upper ray $(a,\infty)$ as a set. | $\{x \mid a<x\}$. In Lean it is Ioi a.
iic | definition | Set.Iic | Define the closed lower ray $(-\infty,b]$ as a set. | $\{x \mid x\le b\}$. In Lean it is Iic b.
iio | definition | Set.Iio | Define the open lower ray $(-\infty,b)$ as a set. | $\{x \mid x<b\}$. In Lean it is Iio b.
letters | notation | - | What do the three letters of an interval name such as Ico mean? | I is for interval. The second letter describes the left end and the third the right end: c closed, o open, i infinite.
read-ico | notation | Set.Ico | Which interval is Ico a b? | $[a,b)$: closed at $a$ and open at $b$, so $a\le x<b$.
read-ioc | notation | Set.Ioc | Which interval is Ioc a b? | $(a,b]$: open at $a$ and closed at $b$, so $a<x\le b$.
read-ioi | notation | Set.Ioi | Which set is Ioi a? | $(a,\infty)$: open at $a$ and infinite on the right, so $a<x$.
read-iic | notation | Set.Iic | Which set is Iic b? | $(-\infty,b]$: infinite on the left and closed at $b$, so $x\le b$.
readable | notation | Set.closedInterval | What are the readable Lean names of Icc, Ico, Ioc, Ioo, Ici, Ioi, Iic and Iio? | In that order: closedInterval, closedOpenInterval, openClosedInterval, openInterval, closedUpperRay, openUpperRay, closedLowerRay, openLowerRay.
membership | theorem | Set.mem_Icc_iff | How is membership in an interval unfolded in a proof? | By its membership lemma: mem_Icc_iff, mem_Ico_iff, and so on for all eight. For example, x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b.
relations | concept | - | Which of $\le$ and $<$ does each interval need? | Icc, Ici and Iic need only $\le$. Ioo, Ioi and Iio need only $<$. Ico and Ioc need both. The definitions assume no law of order.
nonempty | theorem | Set.nonempty_Icc_iff | In a preorder, when is $[a,b]$ nonempty? | Exactly when $a\le b$.
reversed | example | - | In $\mathbb R$, what is $[2,1]$? | The empty set: no $x$ has $2\le x$ and $x\le 1$. An interval with its endpoints in the wrong order is empty; it is not an error.
degenerate | example | - | In a partial order, what are $[a,a]$ and $(a,a)$? | $[a,a]=\{a\}$ and $(a,a)=\varnothing$.
subset | theorem | Set.Icc_subset_Icc_iff | In a preorder with $a\le b$, when is $[a,b]\subseteq[c,d]$? | Exactly when $c\le a$ and $b\le d$.
subset-hypothesis | counterexample | Set.Icc_subset_Icc_iff | Why does the criterion for $[a,b]\subseteq[c,d]$ assume $a\le b$? | An empty interval is contained in every set. In $\mathbb R$, $[2,1]=\varnothing\subseteq[5,6]$, although $5\le 2$ is false.
endpoints | example | - | In a preorder with $a\le b$, what are the least and greatest elements of $[a,b]$? | $a$ and $b$. Each belongs to $[a,b]$, and the definition of the interval makes $a$ a lower bound and $b$ an upper bound.
open-bounds | example | - | In $\mathbb R$ with $a<b$, what are the supremum, infimum, greatest and least elements of $(a,b)$? | The supremum is $b$ and the infimum is $a$. There is no greatest and no least element: such an element would be $b$ or $a$, and neither endpoint belongs to $(a,b)$.
ray-bounds | example | - | In $\mathbb R$, is $[a,\infty)$ bounded? | It is bounded below, with least element $a$. It is not bounded above.
nesting | example | - | In a preorder, how are $(a,b)$, $[a,b)$, $(a,b]$ and $[a,b]$ ordered by inclusion? | $(a,b)\subseteq[a,b)\subseteq[a,b]$ and $(a,b)\subseteq(a,b]\subseteq[a,b]$, because $x<y$ gives $x\le y$.
sets-not-orders | concept | - | Is an interval a new kind of ordered object? | No. An interval is a set of elements of the ordered type. No order on intervals is chosen. They are compared as sets: by containment, by separation, or by the Egli–Milner relation.
between | definition | Between.lean::Between | Define Between a c b. | $a\le c\ \land\ c\le b$. The middle argument is the middle element.
strictly-between | definition | Between.lean::StrictlyBetween | Define StrictlyBetween a c b. | $a<c\ \land\ c<b$. The middle argument is the middle element.
between-interval | concept | Between.lean::Between | How do Between and StrictlyBetween describe intervals? | $c\in[a,b]$ exactly when Between a c b, and $c\in(a,b)$ exactly when StrictlyBetween a c b.
between-le | theorem | Between.lean::Between.le | In a total order, some $c$ is between $a$ and $b$. How do $a$ and $b$ compare? | $a\le b$: Between a c b → a ≤ b. If $c$ is strictly between them, then $a<b$ (StrictlyBetween.lt).
between-weaken | theorem | Between.lean::StrictlyBetween.between | In a total order, does strictly between imply between? | Yes: StrictlyBetween a c b → Between a c b.
dense | definition | Completeness.lean::DenselyOrdered | Define a densely ordered type. | Strictly between any two elements there is a third: $a<b\to\exists c,\ a<c<b$. So $(a,b)$ is nonempty whenever $a<b$.
''')

group('comparisons', 'Comparing sets and intervals', 'SetOrder.lean',
      '$A$, $B$ and $C$ are sets of elements of a type with $\\le$; lowercase letters are elements. '
      'In this topic $a$ and $b$ are elements of the sets or endpoints of intervals, as the card says. '
      '$A\\sqsubseteq B$ is the Egli–Milner relation.', r'''
below | definition | SetBelow | Define: the set $A$ is below the set $B$ (SetBelow A B). | $\forall a\in A,\ \forall b\in B,\ a\le b$. Every element of $A$ is at most every element of $B$.
strictly-below | definition | SetStrictlyBelow | Define: the set $A$ is strictly below the set $B$ (SetStrictlyBelow A B). | $\forall a\in A,\ \forall b\in B,\ a<b$.
cofinal | definition | CofinalDominates | Define CofinalDominates A B. | Every element of $A$ has an element of $B$ above it: $\forall a\in A,\ \exists b\in B,\ a\le b$.
coinitial | definition | CoinitialMinorizes | Define CoinitialMinorizes A B. | Every element of $B$ has an element of $A$ below it: $\forall b\in B,\ \exists a\in A,\ a\le b$.
egli-milner | definition | EgliMilner | Define the Egli–Milner relation $A\sqsubseteq B$. | Both conditions: $\forall a\in A,\ \exists b\in B,\ a\le b$, and $\forall b\in B,\ \exists a\in A,\ a\le b$.
below-upper | theorem | setBelow_iff_upperBounds | Restate SetBelow A B with upper bounds. | $B$ is contained in the set of upper bounds of $A$: SetBelow A B ↔ B ⊆ upperBounds A.
below-lower | theorem | setBelow_iff_lowerBounds | Restate SetBelow A B with lower bounds. | $A$ is contained in the set of lower bounds of $B$: SetBelow A B ↔ A ⊆ lowerBounds B.
empty-below | example | - | Is the empty set below every set? | Yes. SetBelow ∅ B holds vacuously, and so does SetBelow A ∅.
strict-disjoint | theorem | SetStrictlyBelow.disjoint | In a preorder, what do two strictly separated sets have in common? | Nothing. Strictly separated sets are disjoint: SetStrictlyBelow A B → Set.Disjoint A B.
below-trans | theorem | SetBelow.trans | In a preorder, when do SetBelow A B and SetBelow B C give SetBelow A C? | When the middle set $B$ is nonempty.
below-trans-empty | counterexample | SetBelow.trans | Why does transitivity of SetBelow need a nonempty middle set? | With $B=\varnothing$ both hypotheses hold vacuously for any $A$ and $C$. In $\mathbb R$, $\{2\}$ is below $\varnothing$ and $\varnothing$ is below $\{1\}$, and $\{2\}$ is not below $\{1\}$.
em-refl | theorem | EgliMilner.refl | In a preorder, is the Egli–Milner relation reflexive? | Yes, including on the empty set: $A\sqsubseteq A$.
em-trans | theorem | EgliMilner.trans | In a preorder, is the Egli–Milner relation transitive? | Yes: $A\sqsubseteq B$ and $B\sqsubseteq C$ give $A\sqsubseteq C$. No nonempty hypothesis is needed.
em-antisymm | counterexample | exists_egliMilner_not_antisymm | Is the Egli–Milner relation antisymmetric on sets? | No. In a partial order with a strict chain of three elements there are sets $A\ne B$ with $A\sqsubseteq B$ and $B\sqsubseteq A$.
em-empty | example | - | Is $\{a\}\sqsubseteq\varnothing$? | No. The first condition needs an element of $\varnothing$ above $a$. The empty set is related only to itself.
icc-below | theorem | Intervals.lean::Set.setBelow_Icc_iff | In a preorder with $a\le b$ and $c\le d$, when is $[a,b]$ below $[c,d]$? | Exactly when $b\le c$. The inner endpoints are compared.
icc-strictly-below | theorem | Intervals.lean::Set.setStrictlyBelow_Icc_iff | In a preorder with $a\le b$ and $c\le d$, when is $[a,b]$ strictly below $[c,d]$? | Exactly when $b<c$.
icc-em | theorem | Intervals.lean::Set.egliMilner_Icc_iff | In a preorder with $a\le b$ and $c\le d$, when is $[a,b]\sqsubseteq[c,d]$? | Exactly when $a\le c$ and $b\le d$. Corresponding endpoints are compared.
three | example | - | In $\mathbb R$, compare $[0,2]$ and $[1,3]$ by containment, by separation and by the Egli–Milner relation. | Neither contains the other. $[0,2]$ is not below $[1,3]$, since $2\le 1$ is false. $[0,2]\sqsubseteq[1,3]$ holds, since $0\le 1$ and $2\le 3$. The three comparisons are different relations.
''')

manifest_cards = []
for g in groups:
    (ROOT / (g['slug'] + '.json')).write_text(
        json.dumps(g['cards'], ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    manifest_cards += [dict(id=c['id'], stage=c['stage'], topic=c['topic'], type=c['type'])
                       for c in g['cards']]
ids = [c['id'] for c in manifest_cards]
assert len(ids) == len(set(ids)), 'duplicate card IDs'
manifest = dict(
    version=1, title='Order theory: bounds, extrema and intervals',
    stages=[dict(stage=g['stage'], title=g['title'], file=g['slug'] + '.json',
                 card_ids=[c['id'] for c in g['cards']]) for g in groups],
    cards=manifest_cards)
levels = [dict(id='ordertheory-' + g['slug'], title=g['title'], requires=[],
               card_ids=[c['id'] for c in g['cards']]) for g in groups]
unlocks = dict(version=1, policy='manual-unlock',
               default_unlocked=[level['id'] for level in levels], levels=levels)
for name, data in (('manifest.json', manifest), ('unlock-levels.json', unlocks)):
    (ROOT / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
print(f'Order theory: {len(groups)} topics; {len(ids)} cards.')
