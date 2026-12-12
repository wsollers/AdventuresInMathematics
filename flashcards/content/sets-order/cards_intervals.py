"""Intervals and balls cards: Aim/OrderTheory/Intervals.lean and Aim/MetricSpaces/Spaces."""
I = 'Aim/OrderTheory/Intervals.lean'
M = 'Aim/MetricSpaces/Spaces/'
STANDARD = 'A standard fact. No Lean declaration of the project states it yet.'
PLANNED = 'A standard fact. It is planned under BND-001 and is not yet a Lean declaration of the project.'


def build(group, rows):
    group('intervals', 'intervals-definitions', 'Intervals and rays')
    rows(r'''
n:naming | How are the Lean names Icc, Ico, Ioc, Ioo, Ici, Ioi, Iic and Iio read? | I for interval, then the left end, then the right end: c closed, o open, i infinite. So Ico a b is $[a,b)$ and Ioi a is $(a,\infty)$.
icc | Define the closed interval $[a,b]$. | $\{x\mid a\le x\land x\le b\}$. | Icc | The readable name is closedInterval.
ico | Define the interval $[a,b)$. | $\{x\mid a\le x\land x<b\}$. | Ico | The readable name is closedOpenInterval.
ioc | Define the interval $(a,b]$. | $\{x\mid a<x\land x\le b\}$. | Ioc | The readable name is openClosedInterval.
ioo | Define the open interval $(a,b)$. | $\{x\mid a<x\land x<b\}$. | Ioo | The readable name is openInterval.
ici | Define the closed upper ray $[a,\infty)$. | $\{x\mid a\le x\}$. | Ici | The readable name is closedUpperRay.
ioi | Define the open upper ray $(a,\infty)$. | $\{x\mid a<x\}$. | Ioi | The readable name is openUpperRay.
iic | Define the closed lower ray $(-\infty,b]$. | $\{x\mid x\le b\}$. | Iic | The readable name is closedLowerRay.
iio | Define the open lower ray $(-\infty,b)$. | $\{x\mid x<b\}$. | Iio | The readable name is openLowerRay.
n:mem-lemmas | By what rule are the membership lemmas of the intervals named? | mem, the interval, iff: mem_Icc_iff, mem_Ioo_iff, mem_Ici_iff and so on. Each says that membership is the endpoint condition. | mem_Icc_iff
c:what-order | What do the definitions of the intervals need from the type? | Only the comparisons they write: $\le$ for $[a,b]$ and the closed rays, $<$ for $(a,b)$ and the open rays, both for the half-open intervals. No law of order.
c:infinity | Is $\infty$ an element in $[a,\infty)$? | No. A ray has one endpoint and no condition on the other side. The symbol only says so.
c:icc-between | State $x\in[a,b]$ with betweenness. | $x$ is between $a$ and $b$. And $x\in(a,b)$ says that $x$ is strictly between $a$ and $b$.
''', I)

    group('intervals', 'intervals-theorems', 'Intervals: inclusion, comparison and bounds')
    rows(r'''
icc-nonempty | When is $[a,b]$ nonempty, in a preorder? | Exactly when $a\le b$. | nonempty_Icc_iff
icc-subset | For $a\le b$, when is $[a,b]\subseteq[c,d]$? | Exactly when $c\le a$ and $b\le d$. | Icc_subset_Icc_iff
h:icc-subset-nonempty | Why does the inclusion test for closed intervals assume $a\le b$? | Otherwise $[a,b]$ is empty and lies in every interval, whatever the endpoints are. | Icc_subset_Icc_iff
icc-below | For nonempty closed intervals, when is $[a,b]$ below $[c,d]$? | Exactly when $b\le c$: the inner endpoints are ordered. | setBelow_Icc_iff
icc-strictly-below | For nonempty closed intervals, when is $[a,b]$ strictly below $[c,d]$? | Exactly when $b<c$. | setStrictlyBelow_Icc_iff
icc-egli-milner | For nonempty closed intervals, when does the Egli–Milner comparison hold from $[a,b]$ to $[c,d]$? | Exactly when $a\le c$ and $b\le d$: corresponding endpoints are ordered. | egliMilner_Icc_iff
''', I)
    rows(r'''
c:degenerate | In a partial order, what are $[a,a]$ and $(a,a)$? And $[a,b]$ when $b<a$? | $[a,a]=\{a\}$, $(a,a)=\varnothing$, and $[a,b]=\varnothing$ when $b<a$. | - | ''' + STANDARD + r'''
c:rays-meet | Write $[a,b]$ and $(a,b)$ as intersections of rays. | $[a,b]=[a,\infty)\cap(-\infty,b]$ and $(a,b)=(a,\infty)\cap(-\infty,b)$. | - | ''' + STANDARD + r'''
c:ray-complement | In a total order, what is the complement of $(-\infty,b]$? | $(b,\infty)$. And the complement of $(-\infty,b)$ is $[b,\infty)$. | - | ''' + STANDARD + r''' It is not_le and not_lt read as sets.
c:icc-inter | In a total order, what is $[a,b]\cap[c,d]$? | $[\max(a,c),\ \min(b,d)]$. | - | ''' + STANDARD + r''' It is max_le_iff and le_min_iff read as sets.
c:bounds-icc | For $a\le b$, give the maximum, minimum, supremum and infimum of $[a,b]$. | The maximum and the supremum are $b$. The minimum and the infimum are $a$. | - | ''' + PLANNED + r'''
c:bounds-ioo | For real numbers $a<b$, give the supremum, infimum, maximum and minimum of $(a,b)$. | The supremum is $b$ and the infimum is $a$. There is no maximum and no minimum. | - | ''' + PLANNED + r''' It uses that the order is dense.
c:bounds-ico | For real numbers $a<b$, give the extrema of $[a,b)$. | The minimum and the infimum are $a$. The supremum is $b$. There is no maximum. | - | ''' + PLANNED + r'''
c:bounds-rays | Which rays of real numbers are bounded above? Give their suprema. | $(-\infty,b]$ and $(-\infty,b)$, each with supremum $b$. Only the first has a maximum. The rays $[a,\infty)$ and $(a,\infty)$ are not bounded above. | - | ''' + PLANNED + r'''
c:upper-bounds-ioo | For real numbers $a<b$, what is the set of upper bounds of $(a,b)$? | The ray $[b,\infty)$. Its least element $b$ is the supremum. | - | ''' + PLANNED + r'''
c:interval-characterised | Which property do all the intervals and rays share? | If $x$ and $y$ belong to the set and $z$ is between them, then $z$ belongs to the set. | - | ''' + STANDARD + r'''
''', I)

    group('intervals', 'balls', 'Balls in a metric space')
    rows(r'''
d:metric | State the laws of a distance $d$ on $X$ with values in an ordered field. | $d(x,x)=0$. $d(x,y)\ge 0$. $d(x,y)=0\Rightarrow x=y$. $d(x,y)=d(y,x)$. $d(x,z)\le d(x,y)+d(y,z)$. | MetricSpace | The Lean names are dist_self, dist_nonneg, eq_of_dist_eq_zero, dist_comm and dist_triangle.
''', M + 'MetricSpaces.lean')
    rows(r'''
open-ball | Define the open ball with center $x$ and radius $r$. | $\{y\mid d(x,y)<r\}$. | openBall | There is no notation for a ball: it is written openBall x r.
closed-ball | Define the closed ball with center $x$ and radius $r$. | $\{y\mid d(x,y)\le r\}$. | closedBall
mem-open-ball | When is $y$ in the open ball with center $x$ and radius $\varepsilon$? | Exactly when $d(y,x)<\varepsilon$. Equally, when $d(x,y)<\varepsilon$. | mem_openBall | The second form is mem_openBall'.
center-mem | When does the center belong to its open ball of radius $\varepsilon$? | Exactly when $0<\varepsilon$. | center_mem_openBall
open-ball-empty | When is the open ball of radius $\varepsilon$ empty? | Exactly when $\varepsilon\le 0$. | openBall_eq_empty
open-ball-nonempty | When is the open ball of radius $\varepsilon$ nonempty? | Exactly when $0<\varepsilon$. | nonempty_openBall
''', M + 'MetricBalls.lean')
    rows(r'''
c:closed-ball-zero | What is the closed ball of radius $0$ with center $x$? Of a negative radius? | $\{x\}$, and $\varnothing$. | - | ''' + STANDARD + r'''
c:ball-inclusions | How do the open and the closed ball with the same center and radius compare? And balls of radii $r\le s$? | The open ball is a subset of the closed ball. The ball of radius $r$ is a subset of the ball of radius $s$. | - | ''' + STANDARD + r'''
c:ball-on-line | On the real line with $d(x,y)=|x-y|$, what are the open and the closed ball with center $x$ and radius $r$? | The intervals $(x-r,\ x+r)$ and $[x-r,\ x+r]$. | - | ''' + PLANNED + r'''
c:interval-as-ball | Write the interval $(a,b)$ of real numbers as a ball. | The open ball with center $\frac{a+b}{2}$ and radius $\frac{b-a}{2}$. | - | ''' + PLANNED + r'''
''', M + 'MetricBalls.lean')

    group('intervals', 'bounded-sets', 'Bounded sets, diameter and distance to a set')
    rows(r'''
pair-distances | Define the set of pair distances of $S$ and $T$. | $\{r\mid\exists x\in S,\ \exists y\in T,\ r=d(x,y)\}$. | pairDistances
metric-bounded | Define a bounded set in a metric space. | The distances between pairs of points of $S$ are bounded above. | IsBounded | The empty set is bounded.
bounded-by-balls | State "bounded" in a metric space with balls. | $S$ is bounded exactly when, for every center $x$, some open ball with center $x$ and positive radius contains $S$. | isBounded_iff_forall_center
balls-bounded | Are open and closed balls bounded? | Yes, both. | isBounded_openBall | The closed form is isBounded_closedBall.
finite-union-bounded | Is a union of finitely many bounded sets bounded? | Yes. | isBounded_fin_iUnion
diameter | Define: $d$ is the diameter of $S$. | $d=0$ when $S$ is empty. Otherwise $d$ is the supremum of the distances between pairs of points of $S$. | IsDiam
diameter-exists | When does a set have a diameter? | When it is bounded and the distances lie in a complete ordered field. | exists_isDiam
diameter-mono | If $S\subseteq T$, how do the diameters compare? | The diameter of $S$ is at most the diameter of $T$. | isDiam_mono
diameter-ball | For $r\ge 0$, bound the diameters of the open and the closed ball of radius $r$. | The diameter of the open ball is at most that of the closed ball, which is at most $2r$. | diam_bounds_of_balls
cx:diameter-ball-strict | Can the diameter of a ball of radius $r$ be less than $2r$? | Yes. In a space with one point every ball has diameter $0$.
diameter-union | If $S$ and $T$ have a common point, bound the diameter of $S\cup T$. | It is at most the sum of the diameters of $S$ and $T$. | isDiam_union_le_add
set-distance | Define: $d$ is the distance between the sets $S$ and $T$. | $d$ is the infimum of the distances $d(x,y)$ with $x\in S$ and $y\in T$. | IsSetDistance
point-distance | Define the distance from a point $x$ to a set $S$. | The distance between $\{x\}$ and $S$: the infimum of $d(x,y)$ over $y\in S$. | IsPointDistance
distance-zero | For a nonempty $S$, when is the distance from $x$ to $S$ zero? | Exactly when $x$ is in the closure of $S$. | isPointDistance_zero_iff_mem_closure
distance-lipschitz | For a nonempty $S$, compare the distances from $x$ and from $y$ to $S$. | They differ by at most $d(x,y)$. | abs_sub_pointDistance_le
c:two-bounded | The project has two meanings of "bounded". What are they? | In an order: bounded above and bounded below. In a metric space: the distances between pairs of points are bounded above. On the real line the two agree. | - | That they agree on the real line is planned under BND-001 and is not yet a Lean declaration.
''', M + 'MetricSubsets.lean')
