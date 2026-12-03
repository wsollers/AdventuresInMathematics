"""Original recall prompts for the Calculus I theory syllabus.

The section references are reading/verification references, not quotations.
Each row is one definition, theorem, method, or counterexample.
"""

BASE = 'https://openstax.org/books/calculus-volume-1/pages/'
RA = 'https://www.jirka.org/ra/html/'
V2 = 'https://openstax.org/books/calculus-volume-2/pages/'

# Use more specific reading references for material beyond a group's main section.
READINGS = {
    ('continuity-theory', 'uniform'): RA + 'sec_unifcont.html',
    ('continuity-theory', 'heine-cantor'): RA + 'sec_unifcont.html',
    ('continuity-theory', 'uniform-counterexample'): RA + 'sec_unifcont.html',
    ('derivative-theorems', 'cauchy-mvt'): RA + 'sec_mvt.html',
    ('derivative-theorems', 'darboux'): RA + 'sec_mvt.html',
    ('derivative-theorems', 'derivative-discontinuous'): RA + 'sec_mvt.html',
    ('integral-definitions', 'upper-lower'): RA + 'sec_rint.html',
    ('integral-definitions', 'darboux'): RA + 'sec_rint.html',
    ('integral-theorems', 'monotone'): RA + 'sec_rintprop.html',
    ('taylor-theory', 'power-series'): V2 + '6-1-power-series-and-functions',
    ('taylor-theory', 'radius'): V2 + '6-1-power-series-and-functions',
    ('taylor-theory', 'termwise-derivative'): V2 + '6-2-properties-of-power-series',
    ('taylor-theory', 'termwise-integral'): V2 + '6-2-properties-of-power-series',
}
for key in ['inverse', 'arccot', 'arcsec', 'arccsc', 'arccot-derivative', 'arcsec-derivative', 'arccsc-derivative']:
    READINGS['differentiation-theory', key] = BASE + '3-7-derivatives-of-inverse-functions'
for key in ['at-positive-infinity', 'at-negative-infinity', 'infinite-at-infinity', 'horizontal-asymptote', 'slant-asymptote']:
    READINGS['limit-theory', key] = BASE + '4-6-limits-at-infinity-and-asymptotes'
for key in ['newton', 'newton-local', 'newton-failure']:
    READINGS['derivative-applications', key] = BASE + '4-9-newtons-method'


def add_theory(topic, card, topics):
    def section(slug, title, reference, text):
        topic(slug, title)
        # Keep old stages 9–21 and geometry stages 22+ stable; theory uses 100+.
        topics[-1]['stage'] = 100 + sum(t['stage'] >= 100 for t in topics[:-1])
        url = reference if reference.startswith('https:') else BASE + reference
        for line in text.strip().splitlines():
            key, kind, front, back = line.split(' | ')
            card(key, front, back, 'Real-valued, single-variable calculus. Read all hypotheses as part of the statement.', kind=kind)
            topics[-1]['cards'][-1]['source'] = {
                'note': 'Original Calculus I recall card. The reading reference provides related textbook discussion; this is not a claim of formal Lean verification.',
                'url': READINGS.get((slug, key), url),
            }

    section('limit-theory', 'Limit definitions and theorems', '2-5-the-precise-definition-of-a-limit', r'''
finite-limit | definition | Give the precise definition of $\lim_{x\to a}f(x)=L$ for $f:D\to\mathbb R$. | Assume $a$ is an accumulation point of $D$. For every $\varepsilon>0$ there is $\delta>0$ such that for every $x\in D$, $0<|x-a|<\delta$ implies $|f(x)-L|<\varepsilon$.
accumulation | definition | What is an accumulation point $a$ of a domain $D\subseteq\mathbb R$? | Every punctured neighborhood of $a$ contains a point of $D$: for every $\delta>0$ some $x\in D$ satisfies $0<|x-a|<\delta$. The point $a$ need not belong to $D$.
punctured | definition | Why is $x=a$ excluded in the definition of a limit? | A limit describes values arbitrarily near $a$, not the value at $a$. Changing or removing $f(a)$ cannot change the limit.
right-limit | definition | Define $\lim_{x\to a^+}f(x)=L$ precisely. | Assume $D$ accumulates at $a$ from the right. For every $\varepsilon>0$ there is $\delta>0$ such that $x\in D$ and $0<x-a<\delta$ imply $|f(x)-L|<\varepsilon$.
left-limit | definition | Define $\lim_{x\to a^-}f(x)=L$ precisely. | Assume $D$ accumulates at $a$ from the left. For every $\varepsilon>0$ there is $\delta>0$ such that $x\in D$ and $0<a-x<\delta$ imply $|f(x)-L|<\varepsilon$.
two-sided | theorem | When do one-sided limits determine a two-sided finite limit? | If the domain accumulates from both sides, $\lim_{x\to a}f(x)=L$ exactly when both one-sided limits exist and equal $L$.
unique | theorem | State uniqueness of a finite limit. | At an accumulation point of the domain, if $f(x)\to L$ and $f(x)\to M$ as $x\to a$, then $L=M$.
local-equality | theorem | When may one replace a function by a simpler expression in a limit? | If $f(x)=g(x)$ on a punctured neighborhood of $a$ in their common domain, their limits at $a$ agree whenever either exists. Equality at $a$ is unnecessary.
bounded | theorem | What local boundedness follows from a finite limit? | If $f(x)\to L\in\mathbb R$ as $x\to a$, then some $\delta>0$ and $M>0$ satisfy $|f(x)|\le M$ whenever $0<|x-a|<\delta$ in the domain.
positive | theorem | What sign information follows if $\lim_{x\to a}f(x)=L>0$? | On some punctured neighborhood of $a$, $f(x)>0$; indeed one can ensure $f(x)>L/2$. Reverse signs if $L<0$.
positive-infinity | definition | Define $\lim_{x\to a}f(x)=+\infty$. | For every $M>0$ there is $\delta>0$ such that $x$ in the domain and $0<|x-a|<\delta$ imply $f(x)>M$. This is divergence to infinity, not a finite real limit.
negative-infinity | definition | Define $\lim_{x\to a}f(x)=-\infty$. | For every $M>0$ there is $\delta>0$ such that $x$ in the domain and $0<|x-a|<\delta$ imply $f(x)<-M$.
at-positive-infinity | definition | Define $\lim_{x\to+\infty}f(x)=L$. | The domain is unbounded above. For every $\varepsilon>0$ there is $A\in\mathbb R$ such that $x\in D$ and $x>A$ imply $|f(x)-L|<\varepsilon$.
at-negative-infinity | definition | Define $\lim_{x\to-\infty}f(x)=L$. | The domain is unbounded below. For every $\varepsilon>0$ there is $A\in\mathbb R$ such that $x\in D$ and $x<A$ imply $|f(x)-L|<\varepsilon$.
infinite-at-infinity | definition | Define $\lim_{x\to+\infty}f(x)=+\infty$. | For every $M>0$ there is $A$ such that all domain points $x>A$ satisfy $f(x)>M$. For $-\infty$ output use $f(x)<-M$; for input $-\infty$ use $x<A$.
vertical-asymptote | definition | When is $x=a$ a vertical asymptote? | At least one one-sided limit of $f(x)$ as $x\to a$ is $+\infty$ or $-\infty$. The two sides need not agree.
horizontal-asymptote | definition | When is $y=L$ a horizontal asymptote? | $f(x)\to L$ as $x\to+\infty$ or as $x\to-\infty$. The two directions can have different asymptotes, and the graph may cross one.
slant-asymptote | definition | Define an oblique asymptote $y=mx+b$. | Here $m\ne0$ and $f(x)-(mx+b)\to0$ in the chosen infinite direction. If these limits exist finitely, $m=\lim f(x)/x$ and $b=\lim(f(x)-mx)$.
oscillation | example | Why does $\lim_{x\to0}\sin(1/x)$ not exist? | Along $x_n=1/(\pi/2+2\pi n)$ the values are $1$; along $y_n=1/(3\pi/2+2\pi n)$ they are $-1$. Both sequences approach zero.
negation | theorem | State the negation of $\lim_{x\to a}f(x)=L$. | There is $\varepsilon_0>0$ such that for every $\delta>0$ some domain point $x$ satisfies $0<|x-a|<\delta$ and $|f(x)-L|\ge\varepsilon_0$.
sequential | theorem | State the sequential criterion for a finite function limit. | At a domain accumulation point $a$, $f(x)\to L$ iff for every sequence $x_n$ in the domain with $x_n\ne a$ and $x_n\to a$, one has $f(x_n)\to L$.
epsilon-example | example | Give a $\delta$ choice proving $\lim_{x\to a}(3x+2)=3a+2$. | For $\varepsilon>0$, choose $\delta=\varepsilon/3$. Then $0<|x-a|<\delta$ gives $|(3x+2)-(3a+2)|=3|x-a|<\varepsilon$.
''')

    section('limit-rules', 'Limit laws and computation', '2-3-the-limit-laws', r'''
constant | theorem | State the constant and identity limit laws. | At a real point $a$, $\lim_{x\to a}c=c$ and $\lim_{x\to a}x=a$.
linear | theorem | State the linearity law for finite limits. | If $f(x)\to L$ and $g(x)\to M$ finitely in the same approach, then $\alpha f(x)+\beta g(x)\to\alpha L+\beta M$ for real constants $\alpha,\beta$.
product | theorem | State the product law for finite limits. | If $f(x)\to L\in\mathbb R$ and $g(x)\to M\in\mathbb R$ in the same approach, then $f(x)g(x)\to LM$.
quotient | theorem | State the quotient law and its essential hypothesis. | If $f(x)\to L$ and $g(x)\to M\ne0$ finitely, then $f(x)/g(x)\to L/M$. The denominator is nonzero sufficiently near the limit point.
power-root | theorem | State the integer power and root limit laws. | If $f(x)\to L$, then $f(x)^n\to L^n$ for integers $n\ge1$. Also $\sqrt[n]{f(x)}\to\sqrt[n]{L}$; for even $n$ require $f(x)\ge0$ near the point and $L\ge0$.
absolute | theorem | What is the absolute-value limit law? | If $f(x)\to L$ finitely, then $|f(x)|\to|L|$. The converse is false: $|x|/x$ has absolute value $1$ but no two-sided limit at zero.
order | theorem | State preservation of inequalities under finite limits. | If $f(x)\le g(x)$ near the point and $f(x)\to L$, $g(x)\to M$, then $L\le M$. Strict inequalities need not remain strict in the limit.
squeeze | theorem | State the squeeze theorem. | If $g(x)\le f(x)\le h(x)$ on a punctured neighborhood and both bounding functions tend to the same finite $L$, then $f(x)\to L$.
bounded-times-zero | theorem | What happens to a bounded function times a function tending to zero? | If $|f(x)|\le M$ near the point and $g(x)\to0$, then $f(x)g(x)\to0$, even if $f$ has no limit.
composition | theorem | When can a limit pass through an outer function? | If $g(x)\to b$ and $f$ is continuous at $b$, then $f(g(x))\to f(b)$, assuming the composition is defined near the point.
polynomial | theorem | How are polynomial and rational limits evaluated at a finite point? | A polynomial tends to its value at the point. A ratio of polynomials tends to the ratio of their values if the denominator's value is nonzero.
cancel | example | Why may one cancel $x-a$ when computing $\lim_{x\to a}(x^2-a^2)/(x-a)$? | For $x\ne a$ the quotient equals $x+a$, so the limit is $2a$. The original expression need not be defined at $a$.
zero-denominator | example | Does a denominator tending to zero determine a quotient's limit? | No. As $x\to0$, $x/x\to1$, $x^2/x\to0$, $1/x^2\to+\infty$, and $1/x$ has no two-sided infinite limit of a single sign.
rational-infinity | theorem | How do polynomial degrees determine a rational function's limit at infinity? | For nonzero polynomials $p,q$, if $\deg p<\deg q$ the limit is $0$; if equal it is the ratio of leading coefficients. If $\deg p>\deg q$, use $p(x)/q(x)\sim(a/b)x^{\deg p-\deg q}$, keeping the direction and sign.
reciprocal-infinity | theorem | State two basic reciprocal infinite-limit rules. | If $f(x)\to+\infty$ or $-\infty$, then $1/f(x)\to0$. If $f(x)\to0$ through positive values, then $1/f(x)\to+\infty$; through negative values it tends to $-\infty$.
indeterminate | definition | What is an indeterminate form? | A pattern of limiting values that alone does not determine the limit, such as $0/0$, $\infty/\infty$, $0\cdot\infty$, $\infty-\infty$, $0^0$, $1^\infty$, or $\infty^0$. These are patterns, not arithmetic identities.
''')

    section('continuity-theory', 'Continuity definitions and theorems', '2-4-continuity', r'''
at-point | definition | Define continuity of $f:D\to\mathbb R$ at $a\in D$. | For every $\varepsilon>0$ there is $\delta>0$ such that $x\in D$ and $|x-a|<\delta$ imply $|f(x)-f(a)|<\varepsilon$. At a domain accumulation point this is $\lim_{x\to a}f(x)=f(a)$.
three-checks | definition | What are the three continuity checks at an interior point? | $f(a)$ is defined, the finite two-sided limit at $a$ exists, and that limit equals $f(a)$.
right | definition | Define right continuity at $a$. | $f(a)$ is defined and $\lim_{x\to a^+}f(x)=f(a)$. Left continuity uses the left-hand limit instead.
interval | definition | What does continuity on $[a,b]$ mean? | Continuity at every interior point, right continuity at $a$, and left continuity at $b$; equivalently continuity relative to the domain $[a,b]$.
removable | definition | Define a removable discontinuity at $a$. | The finite limit $L=\lim_{x\to a}f(x)$ exists, but $f(a)$ is absent or differs from $L$. Defining $f(a)=L$ removes the discontinuity.
jump | definition | Define a jump discontinuity. | Both one-sided limits exist finitely but are unequal. No choice of the value at the point makes the function continuous there.
infinite | definition | What is an infinite discontinuity? | At least one one-sided limit is $+\infty$ or $-\infty$. No finite redefinition at the point removes it.
oscillatory | example | Give a discontinuity that is neither removable nor a jump nor an infinite limit. | $f(x)=\sin(1/x)$ near zero oscillates without any one-sided limit; no value assigned at zero makes it continuous.
algebra | theorem | Which algebraic operations preserve continuity at a point? | Sums, differences, scalar multiples and products of continuous functions are continuous. Their quotient is continuous where its denominator is nonzero.
composition | theorem | State the continuity theorem for a composition. | If $g$ is continuous at $a$ and $f$ is continuous at $g(a)$, then $f\circ g$ is continuous at $a$, provided the composition is defined near $a$ in the domain.
elementary | theorem | Where are elementary functions continuous? | Polynomials are continuous on $\mathbb R$; rational functions where the denominator is nonzero; roots, trigonometric, inverse trigonometric, exponential and logarithmic functions on their real domains.
piecewise | theorem | How is continuity checked at a piecewise junction $a$? | Compute the left limit, right limit and assigned value. For an interior junction all three must agree; check each side using its own formula.
ivt | theorem | State the intermediate value theorem. | If $f$ is continuous on $[a,b]$ with $a<b$, then for every number $y$ between $f(a)$ and $f(b)$ there is $c\in[a,b]$ with $f(c)=y$. Strictly intermediate values are attained in $(a,b)$.
root | theorem | State the sign-change corollary of the intermediate value theorem. | If $f$ is continuous on $[a,b]$ and $f(a)f(b)<0$, then some $c\in(a,b)$ satisfies $f(c)=0$. The theorem does not assert uniqueness.
ivt-hypothesis | example | Why is continuity essential in the sign-change theorem? | On $[-1,1]$, let $f(x)=-1$ for $x<0$ and $f(x)=1$ for $x\ge0$. The endpoint signs differ but the function never vanishes.
evt | theorem | State the extreme value theorem. | If $f$ is continuous on a nonempty closed bounded interval $[a,b]$, it attains both a global minimum and a global maximum there.
boundedness | theorem | What boundedness theorem follows for continuous functions on $[a,b]$? | A continuous real-valued function on a closed bounded interval is bounded: there is $M$ with $|f(x)|\le M$ throughout the interval.
evt-hypotheses | example | Show why the extreme value theorem needs a closed bounded domain. | $f(x)=x$ on $(0,1)$ attains neither endpoint bound, and $f(x)=x$ on $\mathbb R$ is unbounded. Both functions are continuous.
inverse | theorem | State continuity of the inverse of a continuous strictly monotone function on an interval. | If $f$ is continuous and strictly monotone on an interval $I$, it is one-to-one; its inverse on the interval $f(I)$ is continuous and strictly monotone in the same direction.
uniform | definition | Define uniform continuity on a domain $D$. | For every $\varepsilon>0$ there is one $\delta>0$ such that all $x,y\in D$ with $|x-y|<\delta$ satisfy $|f(x)-f(y)|<\varepsilon$. The same $\delta$ works at every point.
heine-cantor | theorem | State uniform continuity on a compact interval. | Every continuous real-valued function on a closed bounded interval is uniformly continuous there.
uniform-counterexample | example | Give a continuous function on an unbounded interval that is not uniformly continuous. | $f(x)=x^2$ on $\mathbb R$: take $x_n=n$, $y_n=n+1/n$. Their distance tends to zero but $f(y_n)-f(x_n)=2+1/n^2$ does not.
''')

    section('derivative-definitions', 'Derivative definitions and local approximation', '3-1-defining-the-derivative', r'''
average-rate | definition | Define the average rate of change from $a$ to $b\ne a$. | $[f(b)-f(a)]/(b-a)$, the slope of the secant through the two graph points.
increment | definition | Define the derivative $f'(a)$ using an increment. | $f'(a)=\lim_{h\to0}[f(a+h)-f(a)]/h$, provided this limit exists as a finite real number. Here $a$ is an interior point of the domain.
point-limit | definition | Give the equivalent point-limit definition of $f'(a)$. | $f'(a)=\lim_{x\to a}[f(x)-f(a)]/(x-a)$, when the finite limit exists.
differentiable | definition | What does it mean for $f$ to be differentiable on an open interval? | At every point of that interval, the derivative exists as a finite real number. A derivative of $+\infty$ or $-\infty$ is not differentiability in this sense.
derivative-function | definition | Define the derivative function and its domain. | $f'$ maps each point where $f$ is differentiable to its derivative. Its domain can be smaller than the domain of $f$.
one-sided | definition | Define one-sided derivatives and their relation to differentiability. | Replace $h\to0$ by $h\to0^+$ or $h\to0^-$ in the difference quotient. At an interior point the derivative exists iff both one-sided derivatives exist finitely and agree.
tangent | definition | What is the tangent line when $f'(a)$ is finite? | $y=f(a)+f'(a)(x-a)$. It is the line through $(a,f(a))$ with slope $f'(a)$, and may cross the graph.
normal | definition | What is the normal line when $f'(a)\ne0$? | The line through $(a,f(a))$ perpendicular to the tangent, with slope $-1/f'(a)$. If $f'(a)=0$, the normal is the vertical line $x=a$.
linearization | definition | Define the linearization of $f$ at $a$. | $L(x)=f(a)+f'(a)(x-a)$. Differentiability gives $f(a+h)=f(a)+f'(a)h+o(h)$ as $h\to0$.
little-o | definition | What does $r(h)=o(h^n)$ as $h\to0$ mean? | For a nonnegative integer $n$, $r(h)/h^n\to0$ through $h\ne0$. It specifies error relative to the scale $h^n$.
differential | definition | Distinguish the differential $dy$ from the actual change $\Delta y$. | At $x=a$, $dy=f'(a)\,dx$, whereas $\Delta y=f(a+dx)-f(a)$. For a differentiable function, $\Delta y-dy=o(dx)$.
units | definition | What units does a derivative have? | Units of the output divided by units of the input. For position measured in meters and time in seconds, velocity has units meters per second.
corner | example | Why is $|x|$ not differentiable at zero? | The left derivative is $-1$ and the right derivative is $1$. The function is continuous, but the slopes do not agree.
vertical-tangent | example | Why does $f(x)=x^{1/3}$ have no finite derivative at zero? | Its difference quotient is $h^{-2/3}\to+\infty$. The graph has a vertical tangent, but the derivative does not exist as a real number.
cusp | example | What happens to the one-sided slopes of $f(x)=|x|^{2/3}$ at zero? | The left slope tends to $-\infty$ and the right slope to $+\infty$, forming a cusp. There is no finite derivative.
''')

    section('differentiation-theory', 'Differentiation rules with hypotheses', '3-3-differentiation-rules', r'''
constant | theorem | State the constant derivative rule. | If $f(x)=c$ on a neighborhood of $a$, then $f'(a)=0$.
linearity | theorem | State linearity of differentiation with hypotheses. | If $f,g$ are differentiable at $a$ and $\alpha,\beta$ are real constants, then $(\alpha f+\beta g)'(a)=\alpha f'(a)+\beta g'(a)$.
product | theorem | State the product rule with hypotheses. | If $f,g$ are differentiable at $a$, then $(fg)'(a)=f'(a)g(a)+f(a)g'(a)$.
quotient | theorem | State the quotient rule with hypotheses. | If $f,g$ are differentiable at $a$ and $g(a)\ne0$, then $(f/g)'(a)=[f'(a)g(a)-f(a)g'(a)]/g(a)^2$.
chain | theorem | State the chain rule with hypotheses at both points. | If $g$ is differentiable at $a$ and $f$ is differentiable at $g(a)$, then $(f\circ g)'(a)=f'(g(a))g'(a)$.
inverse | theorem | State the inverse-function derivative theorem in one variable. | If $f$ is continuously differentiable near $a$ and $f'(a)\ne0$, it has a differentiable local inverse near $b=f(a)$, with $(f^{-1})'(b)=1/f'(a)$.
implicit | theorem | How does one differentiate an identity involving $x$ and $y(x)$ implicitly? | Assume $y$ is differentiable and differentiate both sides with respect to $x$, applying the chain rule to every occurrence of $y$. Solve for $y'$ only where its coefficient is nonzero; the calculation alone does not prove a differentiable branch exists.
logarithmic | theorem | When can logarithmic differentiation be used? | For a differentiable nonzero function $y(x)$ on an interval, $(\ln|y|)'=y'/y$. Differentiate a logarithmic identity and multiply by $y$; variable real powers usually require a positive base.
real-power | theorem | State the real-power differentiation rule with a safe real domain. | For any real $r$ and $x>0$, $\frac{d}{dx}x^r=rx^{r-1}$. Integer powers also admit the usual larger domains; negative powers exclude zero.
arccot | definition | What principal branch convention is used for arccotangent? | $\operatorname{arccot}:\mathbb R\to(0,\pi)$ is the inverse of cotangent restricted to $(0,\pi)$. Other books may choose a different branch.
arcsec | definition | What principal branch convention is used for arcsecant? | $\operatorname{arcsec}$ has domain $(-\infty,-1]\cup[1,\infty)$ and range $[0,\pi]\setminus\{\pi/2\}$, the inverse of secant on that range.
arccsc | definition | What principal branch convention is used for arccosecant? | $\operatorname{arccsc}$ has domain $(-\infty,-1]\cup[1,\infty)$ and range $[-\pi/2,\pi/2]\setminus\{0\}$, the inverse of cosecant on that range.
arccot-derivative | theorem | Differentiate arccotangent with range $(0,\pi)$. | $\frac{d}{dx}\operatorname{arccot}x=-1/(1+x^2)$ for all real $x$.
arcsec-derivative | theorem | Differentiate arcsecant with range $[0,\pi]\setminus\{\pi/2\}$. | $\frac{d}{dx}\operatorname{arcsec}x=1/(|x|\sqrt{x^2-1})$ for $|x|>1$. The absolute value is essential on the negative branch.
arccsc-derivative | theorem | Differentiate arccosecant with range $[-\pi/2,\pi/2]\setminus\{0\}$. | $\frac{d}{dx}\operatorname{arccsc}x=-1/(|x|\sqrt{x^2-1})$ for $|x|>1$.
''')

    section('derivative-theorems', 'Mean-value and derivative theorems', '4-4-the-mean-value-theorem', r'''
continuity | theorem | What continuity follows from differentiability at $a$? | If $f'(a)$ exists finitely, then $f$ is continuous at $a$. The converse is false, as $f(x)=|x|$ at zero shows.
fermat | theorem | State Fermat's stationary-point theorem. | If $f$ has a local maximum or minimum at an interior point $c$ and is differentiable there, then $f'(c)=0$. Endpoints and nondifferentiable extrema are excluded.
rolle | theorem | State Rolle's theorem. | If $a<b$, $f$ is continuous on $[a,b]$, differentiable on $(a,b)$, and $f(a)=f(b)$, then some $c\in(a,b)$ satisfies $f'(c)=0$.
mvt | theorem | State the mean value theorem. | If $a<b$, $f$ is continuous on $[a,b]$ and differentiable on $(a,b)$, then some $c\in(a,b)$ satisfies $f'(c)=[f(b)-f(a)]/(b-a)$.
cauchy-mvt | theorem | State Cauchy's mean value theorem without dividing. | If $f,g$ are continuous on $[a,b]$ and differentiable on $(a,b)$, some $c\in(a,b)$ satisfies $[f(b)-f(a)]g'(c)=[g(b)-g(a)]f'(c)$.
zero-derivative | theorem | What does a zero derivative throughout an interval imply? | If $f'=0$ on an open interval $I$, then $f$ is constant on $I$. A domain consisting of separated intervals may have a different constant on each component.
equal-derivatives | theorem | What follows if two functions have the same derivative on an interval? | If $f'=g'$ throughout an interval, then $f-g$ is constant there; thus two antiderivatives on one interval differ by a constant.
derivative-bound | theorem | State the bound on increments obtained from a bound on the derivative. | If $f$ is continuous on $[a,b]$, differentiable inside, and $m\le f'(x)\le M$ there, then $m(b-a)\le f(b)-f(a)\le M(b-a)$.
lipschitz | theorem | What follows from $|f'|\le M$ on an interval? | If $f$ is differentiable there, $|f(x)-f(y)|\le M|x-y|$ for all $x,y$ in the interval. In particular $f$ is uniformly continuous.
mvt-counterexample | example | Why does Rolle's theorem not apply to $|x|$ on $[-1,1]$? | The endpoint values agree and the function is continuous, but it is not differentiable at zero. Its derivative is never zero where defined.
darboux | theorem | State the intermediate value property of derivatives (Darboux's theorem). | If $f$ is differentiable on an interval and $a<b$ lie in it, every value strictly between $f'(a)$ and $f'(b)$ equals $f'(c)$ for some $c\in(a,b)$, even if $f'$ is discontinuous.
derivative-discontinuous | example | Can a differentiable function have a discontinuous derivative? | Yes. Set $f(0)=0$ and $f(x)=x^2\sin(1/x)$ otherwise. Then $f'(0)=0$, but for $x\ne0$, $f'(x)=2x\sin(1/x)-\cos(1/x)$ does not tend to zero.
''')

    section('higher-derivatives', 'Higher derivatives and smoothness', '3-2-the-derivative-as-a-function', r'''
second | definition | Define the second derivative. | $f''=(f')'$ wherever this derivative exists. It measures the rate of change of the first derivative.
nth | definition | Define the $n$th derivative recursively. | $f^{(0)}=f$ and $f^{(n+1)}=(f^{(n)})'$ wherever defined. The notation $f^{(n)}$ is a derivative, not the power $f^n$.
cn | definition | What does $f\in C^n(I)$ mean? | All derivatives through order $n$ exist and are continuous on $I$. On a closed interval use continuous extension of the interior derivatives to the endpoints.
smooth | definition | What does it mean for $f$ to be smooth on an interval? | $f\in C^\infty$: derivatives of every finite order exist and are continuous. Smoothness alone does not imply equality to a Taylor series.
position | definition | Relate position, velocity, acceleration and jerk in one dimension. | For position $s(t)$, velocity is $v=s'$, acceleration is $a=s''$, and jerk is $j=s^{(3)}$, where these derivatives exist. Speed is $|v|$.
speed | theorem | How do the signs of velocity and acceleration determine whether speed increases? | At a time with $v\ne0$, $\frac{d}{dt}|v|=va/|v|$. Thus speed increases when $va>0$ and decreases when $va<0$. At $v=0$ this formula cannot be used.
leibniz | theorem | State the higher-order product rule. | If $f,g$ are $n$ times differentiable, $(fg)^{(n)}=\sum_{k=0}^n\binom nk f^{(k)}g^{(n-k)}$, with $f^{(0)}=f$ and $g^{(0)}=g$.
power | theorem | Give the $n$th derivative of $x^m$ for nonnegative integers $m,n$. | For $0\le n\le m$, it is $m!x^{m-n}/(m-n)!$; for $n>m$ it is zero.
exponential | theorem | Give the $n$th derivative of $e^{kx}$. | $\frac{d^n}{dx^n}e^{kx}=k^n e^{kx}$ for a real constant $k$ and integer $n\ge1$.
''')

    section('extrema-tests', 'Extrema, monotonicity and derivative tests', '4-5-derivatives-and-the-shape-of-a-graph', r'''
global-max | definition | Define an absolute (global) maximum of $f$ on $D$. | A point $c\in D$ is a global maximizer if $f(c)\ge f(x)$ for every $x\in D$. The maximum value is $f(c)$; the minimum reverses the inequality.
local-extremum | definition | Define a local maximum and a local minimum. | At $c\in D$, some $\delta>0$ makes $f(c)\ge f(x)$ (maximum) or $f(c)\le f(x)$ (minimum) for all $x\in D$ with $|x-c|<\delta$. Endpoints are interpreted relative to $D$.
strict | definition | What makes a local extremum strict? | The relevant inequality is strict for every nearby domain point $x\ne c$. A locally constant function has non-strict extrema but no strict ones.
critical | definition | Define an interior critical number and a stationary point. | An interior domain point $c$ is critical if $f'(c)=0$ or $f'(c)$ does not exist. It is stationary if $f'(c)=0$. Endpoints must also be checked separately in global optimization.
increasing | definition | Define increasing and nondecreasing on an interval. | Strictly increasing means $x<y$ implies $f(x)<f(y)$. Nondecreasing means $x<y$ implies $f(x)\le f(y)$. This deck distinguishes the two explicitly.
decreasing | definition | Define decreasing and nonincreasing on an interval. | Strictly decreasing means $x<y$ implies $f(x)>f(y)$. Nonincreasing means $x<y$ implies $f(x)\ge f(y)$.
monotone | definition | What does it mean for a function to be monotone on an interval? | It is nondecreasing throughout the interval or nonincreasing throughout the interval. Strictly monotone means strictly increasing throughout or strictly decreasing throughout; the direction cannot switch inside the interval.
positive-test | theorem | State the positive-derivative test for monotonicity. | If $f$ is differentiable on an interval and $f'(x)>0$ throughout its interior, then $f$ is strictly increasing (with continuity at included endpoints). If $f'<0$, it is strictly decreasing.
nonnegative-test | theorem | State the nonnegative-derivative criterion. | For differentiable $f$ on an open interval, $f'\ge0$ everywhere iff $f$ is nondecreasing there. Similarly $f'\le0$ iff $f$ is nonincreasing.
strict-converse | example | Must a strictly increasing differentiable function have $f'>0$ everywhere? | No. $f(x)=x^3$ is strictly increasing on $\mathbb R$, but $f'(0)=0$.
first-max | theorem | State the first derivative test for a strict local maximum at $c$. | Assume $f$ is continuous at $c$ and differentiable on both sides nearby. If $f'>0$ just to the left and $f'<0$ just to the right, then $c$ is a strict local maximum.
first-min | theorem | State the first derivative test for a strict local minimum at $c$. | Assume $f$ is continuous at $c$ and differentiable on both sides nearby. If $f'<0$ just to the left and $f'>0$ just to the right, then $c$ is a strict local minimum.
first-neither | theorem | What if the derivative has the same strict sign on both sides of $c$? | If $f$ is continuous at $c$ and differentiable nearby except perhaps there, with $f'>0$ on both sides or $f'<0$ on both sides, then $c$ is neither a local maximum nor a local minimum.
second-min | theorem | State the second derivative test for a local minimum. | If $f$ is twice differentiable near $c$, $f'(c)=0$, and $f''(c)>0$, then $c$ is a strict local minimum.
second-max | theorem | State the second derivative test for a local maximum. | If $f$ is twice differentiable near $c$, $f'(c)=0$, and $f''(c)<0$, then $c$ is a strict local maximum.
second-inconclusive | example | Why is the second derivative test inconclusive when $f''(c)=0$? | At zero, $x^4$ has a minimum, $-x^4$ a maximum, and $x^3$ neither; all have first and second derivatives zero there.
closed-interval | theorem | State the closed-interval method for absolute extrema. | For continuous $f$ on $[a,b]$, compare values at both endpoints and all interior critical numbers. The largest is the absolute maximum and the smallest the absolute minimum. If there are infinitely many critical points, analyze their values rather than assuming a finite list.
unbounded-domain | theorem | How should global optimization on an open or unbounded interval be handled? | Analyze interior critical points together with limiting behavior at excluded endpoints and infinity. A supremum or infimum approached only at an excluded boundary is not an attained extremum.
stationary-not-extreme | example | Give a stationary point that is not an extremum. | For $f(x)=x^3$, $f'(0)=0$, but $f$ increases through zero, so zero is neither a local maximum nor a local minimum.
''')

    section('concavity', 'Concavity, convexity and inflection', '4-5-derivatives-and-the-shape-of-a-graph', r'''
convex | definition | Define convexity (concavity up) on an interval without derivatives. | For all $x,y$ in the interval and $0\le t\le1$, $f((1-t)x+ty)\le(1-t)f(x)+tf(y)$. The graph lies at or below each chord.
concave | definition | Define concavity down on an interval without derivatives. | For all $x,y$ in the interval and $0\le t\le1$, $f((1-t)x+ty)\ge(1-t)f(x)+tf(y)$. The graph lies at or above each chord.
strict | definition | Define strict convexity. | The convexity inequality is strict whenever $x\ne y$ and $0<t<1$. Strict concavity reverses that strict inequality.
first-derivative | theorem | Characterize convexity using the first derivative. | For differentiable $f$ on an open interval, $f$ is convex iff $f'$ is nondecreasing. It is concave iff $f'$ is nonincreasing.
second-derivative | theorem | Characterize convexity using the second derivative. | For twice differentiable $f$ on an open interval, $f$ is convex iff $f''\ge0$ throughout, and concave iff $f''\le0$ throughout.
strict-test | theorem | What strict concavity conclusions follow from $f''>0$ or $f''<0$? | If $f''>0$ throughout an interval, $f$ is strictly convex there; if $f''<0$, it is strictly concave. These are sufficient, not necessary: $x^4$ is strictly convex despite $f''(0)=0$.
tangent-bound | theorem | How does a differentiable convex function compare with its tangents? | On a convexity interval, $f(x)\ge f(a)+f'(a)(x-a)$ for all $x,a$ in the interval. For a concave function the inequality reverses.
inflection | definition | Define an inflection point using a genuine change of concavity. | A graph point $(c,f(c))$ where $f$ is continuous and changes from strictly concave up on one side to strictly concave down on the other, or conversely. A linear interval alone does not count as a change.
inflection-test | theorem | Give a sufficient second-derivative sign test for an inflection point. | If $f$ is continuous at $c$, twice differentiable on either side nearby, and $f''$ has opposite strict signs on the two sides, then $(c,f(c))$ is an inflection point.
necessary | theorem | What must hold at an inflection point if $f''(c)$ exists? | Under the differentiability and one-sided concavity assumptions, $f''(c)=0$. Thus candidates occur where $f''=0$ or is undefined, but a change of concavity must still be verified.
zero-not-enough | example | Why does $f''(c)=0$ not prove an inflection point? | For $f(x)=x^4$, $f''(0)=0$ but $f''(x)=12x^2>0$ on both sides. The concavity does not change.
undefined | example | Can an inflection point occur where the derivative does not exist finitely? | Yes: $x^{1/3}$ is continuous at zero, strictly concave up to the left and strictly concave down to the right, but has a vertical tangent there. This deck does not require a finite tangent in its definition of inflection.
''')

    section('lhopital', "L'Hopital and indeterminate forms", '4-8-lhopitals-rule', r'''
zero-form | theorem | State L'Hopital's rule for $0/0$ at a finite endpoint, from one side. | Suppose $f,g$ are differentiable on that punctured one-sided interval, $g$ and $g'$ are nonzero there, and $f(x)\to0$, $g(x)\to0$. If $f'(x)/g'(x)\to L\in\mathbb R\cup\{\pm\infty\}$, then $f(x)/g(x)\to L$ in the same approach.
infinity-form | theorem | State a standard $\infty/\infty$ version of L'Hopital's rule. | Suppose $f,g$ are differentiable in the approaching interval, $g,g'$ are nonzero there, and each of $f,g$ tends to a signed infinity. If $f'/g'\to L\in\mathbb R\cup\{\pm\infty\}$, then $f/g\to L$.
infinite-endpoint | theorem | How does L'Hopital's rule apply at infinity or to two-sided limits? | The same hypotheses apply on a tail $(A,\infty)$ or $(-\infty,A)$ for limits at infinity. For a two-sided limit at a finite point, apply the one-sided rule on each side and check the results agree.
not-quotient-rule | theorem | What expression is used in L'Hopital's rule? | Replace $f/g$ by $f'/g'$ only to evaluate the limit under the theorem's hypotheses. Do not use $(f/g)'$, and do not claim $f/g=f'/g'$ as functions.
repeated | theorem | When is repeated use of L'Hopital valid? | Before each application verify a permitted indeterminate quotient form, differentiability, a nonzero denominator derivative, and the eventual derivative-ratio limit. Stop when the new quotient can be evaluated directly.
failure | example | Does failure of the derivative-ratio limit imply failure of the original limit? | No. As $x\to+\infty$, $(x+\sin x)/x\to1$, but the derivative ratio $1+\cos x$ has no limit. L'Hopital is a sufficient criterion, not an equivalence.
wrong-form | example | Why may L'Hopital not be used on $(x+1)/(x+2)$ as $x\to0$? | The quotient tends to $1/2$, not an indeterminate form. Differentiating numerator and denominator would give $1$, which is wrong.
product | theorem | How is an indeterminate $0\cdot\infty$ product prepared for L'Hopital? | Rewrite $fg$ as $f/(1/g)$ or $g/(1/f)$ where defined, and check that the resulting quotient is $0/0$ or $\infty/\infty$ before applying the rule.
difference | theorem | How can an indeterminate $\infty-\infty$ form be transformed? | Combine into one fraction, factor, or rationalize to obtain a quotient. Verify the quotient's form and hypotheses; differentiating the two separate terms is not L'Hopital's rule.
powers | theorem | How are $0^0$, $1^\infty$ and $\infty^0$ limit forms treated? | For positive base $u(x)$ set $y=u(x)^{v(x)}$, so $\ln y=v\ln u$. Find the limit $\ell$ of this logarithm, using a quotient if needed; then $y\to e^\ell$ for finite $\ell$, to $0$ if $\ell=-\infty$, or to $+\infty$ if $\ell=+\infty$.
example-exp | example | Use L'Hopital to evaluate $\lim_{x\to0}(e^x-1-x)/x^2$. | This is $0/0$. The derivative ratio is $(e^x-1)/(2x)$, again $0/0$; its derivative ratio is $e^x/2\to1/2$. The hypotheses hold on each punctured side.
example-power | example | Evaluate $\lim_{x\to0^+}x^x$. | $\ln(x^x)=x\ln x=\ln x/(1/x)\to0$ by L'Hopital, since the derivative ratio is $-x\to0$. Thus $x^x\to e^0=1$.
growth | theorem | Compare logarithmic, positive-power and exponential growth at $+\infty$. | For $p>0$ and $a>1$, $\ln x/x^p\to0$ and $x^p/a^x\to0$. These compare rates of growth, not numerical inequalities for every positive $x$.
''')

    section('taylor-theory', 'Taylor polynomials, remainders and higher-order tests', 'https://openstax.org/books/calculus-volume-2/pages/6-3-taylor-and-maclaurin-series', r'''
polynomial | definition | Define the order-$n$ Taylor polynomial centered at $a$. | If the derivatives through order $n$ exist at $a$, $T_n(x)=\sum_{k=0}^n f^{(k)}(a)(x-a)^k/k!$. Its degree is at most $n$.
maclaurin | definition | What is a Maclaurin polynomial? | A Taylor polynomial centered at zero: $T_n(x)=\sum_{k=0}^n f^{(k)}(0)x^k/k!$.
matching | theorem | What derivative-matching property characterizes a Taylor polynomial? | $T_n^{(k)}(a)=f^{(k)}(a)$ for $0\le k\le n$. It is the unique polynomial of degree at most $n$ with those derivative values.
remainder | definition | Define the Taylor remainder. | $R_n(x)=f(x)-T_n(x)$. It is the exact error, with sign, made by replacing $f(x)$ by its order-$n$ Taylor polynomial.
lagrange | theorem | State Taylor's theorem with Lagrange remainder under a sufficient smoothness hypothesis. | If $f\in C^{n+1}$ on an open interval containing the segment from $a$ to $x\ne a$, then for some $\xi$ strictly between $a$ and $x$, $f(x)=T_n(x)+\frac{f^{(n+1)}(\xi)}{(n+1)!}(x-a)^{n+1}$.
error-bound | theorem | State the Taylor error bound from a derivative bound. | Under Taylor's hypotheses, if $|f^{(n+1)}(t)|\le M$ on the segment from $a$ to $x$, then $|R_n(x)|\le M|x-a|^{n+1}/(n+1)!$.
integral-remainder | theorem | State Taylor's formula with integral remainder. | If $f\in C^{n+1}$ on an interval containing $a,x$, then $R_n(x)=\frac1{n!}\int_a^x f^{(n+1)}(t)(x-t)^n\,dt$, with the oriented integral when $x<a$.
peano | theorem | State the local Taylor expansion with a little-o remainder. | If $f\in C^n$ near $a$, then $f(a+h)=\sum_{k=0}^n f^{(k)}(a)h^k/k!+o(h^n)$ as $h\to0$.
series | definition | Define the Taylor series at $a$. | If all derivatives exist at $a$, its formal Taylor series is $\sum_{k=0}^\infty f^{(k)}(a)(x-a)^k/k!$. Its convergence and its equality to $f(x)$ require separate justification.
remainder-criterion | theorem | When does the Taylor series represent $f(x)$? | At a fixed $x$, the Taylor partial sums converge to $f(x)$ exactly when $R_n(x)=f(x)-T_n(x)\to0$ as $n\to\infty$.
analytic | definition | What does it mean for a real function to be analytic at $a$? | In some neighborhood of $a$, the function equals a convergent power series centered at $a$; the coefficients must be $f^{(n)}(a)/n!$.
power-series | definition | Define a power series centered at $a$. | A series $\sum_{n=0}^\infty c_n(x-a)^n$ with constant coefficients $c_n$. Its sum, where it converges, is the limit of its finite partial sums.
radius | theorem | State the radius-of-convergence theorem for a power series. | There is $R\in[0,\infty]$ such that the series converges absolutely for $|x-a|<R$ and diverges for $|x-a|>R$. If $0<R<\infty$, test the two boundary points $a-R$ and $a+R$ separately.
termwise-derivative | theorem | When may a power series be differentiated term by term? | Inside its radius $R>0$, $\frac{d}{dx}\sum_{n=0}^\infty c_n(x-a)^n=\sum_{n=1}^\infty n c_n(x-a)^{n-1}$. The differentiated series has the same radius, but endpoint convergence may change.
termwise-integral | theorem | When may a power series be integrated term by term? | Inside its radius $R>0$, integrating from $a$ to $x$ gives $\sum_{n=0}^\infty c_n(x-a)^{n+1}/(n+1)$. This series has the same radius; endpoint behavior requires separate analysis.
smooth-not-analytic | example | Give a smooth function whose Taylor series at zero does not represent it near zero. | Let $f(0)=0$ and $f(x)=e^{-1/x^2}$ for $x\ne0$. Every derivative at zero is zero, so its Taylor series is zero, but $f(x)>0$ when $x\ne0$.
higher-min | theorem | State the higher-derivative test for a strict local minimum. | Suppose $f\in C^n$ near $c$, $n\ge2$ is even, $f'(c)=\cdots=f^{(n-1)}(c)=0$, and $f^{(n)}(c)>0$. Then $c$ is a strict local minimum.
higher-max | theorem | State the higher-derivative test for a strict local maximum. | Suppose $f\in C^n$ near $c$, $n\ge2$ is even, all derivatives of orders $1$ through $n-1$ vanish at $c$, and $f^{(n)}(c)<0$. Then $c$ is a strict local maximum.
higher-odd | theorem | What if the first nonzero derivative at a stationary point has odd order $n\ge3$? | For $f\in C^n$ near $c$ with derivatives $1$ through $n-1$ zero and $f^{(n)}(c)\ne0$, $f(x)-f(c)$ changes sign at $c$, so there is no local extremum. Also $f''$ changes sign, giving an inflection point.
all-zero | example | What if every derivative at the point vanishes? | The higher-derivative test is inconclusive. The smooth function $e^{-1/x^2}$, extended by zero, has a strict minimum; its negative has a strict maximum, despite identical zero derivatives at the point.
error-example | example | Bound the error in approximating $e^{0.1}$ by $1+0.1+0.1^2/2$. | On $[0,0.1]$, the third derivative is $e^t\le e^{0.1}$. Thus the absolute error is at most $e^{0.1}(0.1)^3/6$.
''')

    section('derivative-applications', 'Derivative applications and numerical methods', '4-7-applied-optimization-problems', r'''
related-rates | definition | What is the method of related rates? | Express a relation between quantities depending on time, differentiate that relation with the chain rule, then substitute the values at the requested instant and solve for the unknown rate.
rate-example | example | A circle has time-dependent radius $r(t)$. Relate its area rate to its radius rate. | From $A=\pi r^2$, $dA/dt=2\pi r\,dr/dt$. Substitute the instantaneous radius only after differentiating.
optimization | definition | What are the main steps in a one-variable optimization problem? | Identify the objective and feasible domain, use constraints to reduce to one variable, find interior critical points, check boundaries and limiting behavior, and justify which value is globally optimal.
linear-error | theorem | Give a quadratic bound on linearization error. | If $f\in C^2$ on the segment between $a$ and $x$ and $|f''|\le M$ there, then $|f(x)-f(a)-f'(a)(x-a)|\le M|x-a|^2/2$.
relative-error | definition | Define absolute, relative and percentage error. | Absolute error is $|\text{approximation}-\text{true value}|$. Relative error divides this by the absolute true value, when nonzero. Percentage error is $100$ times relative error.
newton | definition | State Newton's iteration for solving $f(x)=0$. | $x_{n+1}=x_n-f(x_n)/f'(x_n)$ when $f'(x_n)\ne0$. The next iterate is the x-intercept of the tangent at $x_n$.
newton-local | theorem | Give a sufficient local convergence condition for Newton's method. | If $f\in C^2$ near a root $r$ with $f'(r)\ne0$, then for an initial guess sufficiently close to $r$, Newton's method is defined and converges to $r$, with $|x_{n+1}-r|\le C|x_n-r|^2$ locally.
newton-failure | example | Can Newton's method cycle without reaching a root? | Yes. For $f(x)=x^3-2x+2$, starting at $0$ gives $x_1=1$ and $x_2=0$, repeating forever. An arbitrary starting guess has no convergence guarantee.
bisection | theorem | State the bisection guarantee. | If $f$ is continuous on $[a,b]$ and $f(a)f(b)<0$, repeatedly retain a half-interval with a sign change (or stop at an exact zero). After $n$ halvings its width is $(b-a)/2^n$, and its midpoint is within $(b-a)/2^{n+1}$ of a root in that bracket.
curve-sketch | definition | What information should a derivative-based curve sketch combine? | Domain and discontinuities; intercepts and symmetry; endpoint and infinite limits/asymptotes; critical points and signs of $f'$; concavity and inflection via $f''$. Respect gaps in the domain when making sign intervals.
rectangle | example | Among rectangles with fixed perimeter $P>0$, which has maximum area? | With side $x\in[0,P/2]$, $A(x)=x(P/2-x)$. Then $A'=P/2-2x=0$ at $x=P/4$, and $A''=-2<0$. Endpoint areas are zero, so the square of side $P/4$ uniquely maximizes area at $P^2/16$.
box | example | Cut squares of side $x$ from the corners of a square sheet of side $s>0$ and fold an open box. Which cut maximizes volume? | $V(x)=x(s-2x)^2$ for $0\le x\le s/2$. Then $V'=(s-2x)(s-6x)$: positive before $s/6$, negative after. The endpoints have zero volume, so $x=s/6$ gives maximum $2s^3/27$.
closed-cylinder | example | A closed cylinder has fixed volume $V>0$. What proportions minimize its surface area? | With radius $r>0$, $h=V/(\pi r^2)$ and $S(r)=2\pi r^2+2V/r$. Then $S'=4\pi r-2V/r^2=0$ gives $r^3=V/(2\pi)$, hence $h=2r$. Since $S''=4\pi+4V/r^3>0$, this is the unique global minimum.
distance-square | example | Find the point on $y=x$ closest to $(2,0)$ using optimization. | Minimize squared distance $D(x)=(x-2)^2+x^2$. Since square root is increasing, this also minimizes distance. $D'=4x-4$ gives $x=1$; $D''=4>0$. The closest point is $(1,1)$, at distance $\sqrt2$.
profit | example | A product has price $p(q)=A-Bq$ and cost $C(q)=F+cq$, where $A>c\ge0$, $B>0$. Maximize profit over $0\le q\le A/B$. | Profit is $\Pi(q)=(A-c)q-Bq^2-F$. Since $\Pi'=A-c-2Bq$, the maximizer is $q=(A-c)/(2B)$; $\Pi''=-2B<0$. This is a continuous-quantity model; integer quantities require checking neighboring feasible integers.
marginal | definition | Define marginal cost, marginal revenue and marginal profit in a differentiable model. | They are $C'(q)$, $R'(q)$ and $\Pi'(q)=R'(q)-C'(q)$. An interior differentiable profit optimum must satisfy $R'(q)=C'(q)$, but this alone does not prove a maximum.
sign-chart | example | Determine monotonicity and local extrema of $f(x)=x^3-3x$. | $f'=3(x-1)(x+1)$ is positive on $(-\infty,-1)$ and $(1,\infty)$, negative on $(-1,1)$. Thus $f$ increases, decreases, then increases; it has a local maximum $f(-1)=2$ and local minimum $f(1)=-2$. Neither is global on $\mathbb R$.
absolute-extrema | example | Find the absolute extrema of $f(x)=x^3-3x$ on $[-2,3]$. | Candidates are endpoints $-2,3$ and critical numbers $-1,1$. Their values are $-2,18,2,-2$. The absolute maximum is $18$ at $3$; the absolute minimum is $-2$ at both $-2$ and $1$.
''')

    section('derivative-rule-applications', 'Worked applications of differentiation rules', '3-6-the-chain-rule', r'''
linearity | example | Differentiate $f(x)=3x^5-2x^2+7$. | By linearity and the power/constant rules, $f'(x)=15x^4-4x$ for all real $x$.
product | example | Differentiate $f(x)=x^2e^x$. | Product rule: $f'(x)=(2x)e^x+x^2e^x=e^x(x^2+2x)$. Differentiating each factor and multiplying the results would be incorrect.
quotient | example | Differentiate $f(x)=(x^2+1)/(x-1)$ and state the domain. | For $x\ne1$, $f'(x)=[2x(x-1)-(x^2+1)]/(x-1)^2=(x^2-2x-1)/(x-1)^2$.
chain-power | example | Differentiate $f(x)=(3x^2+1)^5$. | Chain rule: $f'(x)=5(3x^2+1)^4\cdot6x=30x(3x^2+1)^4$.
chain-trig | example | Differentiate $f(x)=\sin(x^2)$, using radians. | $f'(x)=\cos(x^2)\cdot2x$. The outer derivative is evaluated at the inner function.
nested-chain | example | Differentiate $f(x)=e^{\sin(x^2)}$. | Work from outside inward: $f'(x)=e^{\sin(x^2)}\cos(x^2)\,2x$.
product-chain | example | Differentiate $f(x)=x^2\sin(3x)$. | Product and chain rules give $f'(x)=2x\sin(3x)+3x^2\cos(3x)$.
reciprocal | example | Differentiate $f(x)=1/(1+x^2)$. | Write $f(x)=(1+x^2)^{-1}$: $f'(x)=-(1+x^2)^{-2}\cdot2x=-2x/(1+x^2)^2$.
log-chain | example | Differentiate $f(x)=\ln(1+x^2)$. | The argument is positive for all real $x$. By the chain rule, $f'(x)=2x/(1+x^2)$.
inverse | example | If $f(2)=5$ and $f'(2)=3$, what is $(f^{-1})'(5)$? | Assuming a differentiable local inverse at $5$, the inverse rule gives $(f^{-1})'(5)=1/f'(2)=1/3$. For example, $f\in C^1$ near $2$ with $f'(2)=3$ guarantees such a local inverse.
inverse-trig | example | Differentiate $f(x)=\arcsin(2x)$. | $f'(x)=2/\sqrt{1-4x^2}$ for $|x|<1/2$. The function is defined at $x=\pm1/2$, but this finite-derivative formula is not valid at those endpoints.
implicit-circle | example | For a differentiable branch of $x^2+y^2=25$, find $y'$. | Differentiation gives $2x+2yy'=0$, so $y'=-x/y$ where $y\ne0$. At $(\pm5,0)$ the circle has a vertical tangent; solving for a finite $y'$ fails.
implicit-second | example | Find $y''$ on a differentiable branch of $x^2+y^2=25$ where $y\ne0$. | From $1+(y')^2+yy''=0$, $y''=-[1+(y')^2]/y$. Substituting $y'=-x/y$ and $x^2+y^2=25$ gives $y''=-25/y^3$.
variable-power | example | Differentiate $y=x^x$ for $x>0$. | Take logarithms: $\ln y=x\ln x$, so $y'/y=\ln x+1$. Thus $y'=x^x(\ln x+1)$.
log-product | example | Use logarithmic differentiation on $y=x^2\sqrt{x+1}/(x+2)^3$ for $x>0$. | $\ln y=2\ln x+\tfrac12\ln(x+1)-3\ln(x+2)$, so $y'=y[2/x+1/(2(x+1))-3/(x+2)]$.
second-chain | example | Find the second derivative of $f(x)=\sin(x^2)$. | First $f'=2x\cos(x^2)$. Apply product and chain rules again: $f''=2\cos(x^2)-4x^2\sin(x^2)$.
leibniz | example | Find $\frac{d^n}{dx^n}(x^2e^x)$ for integer $n\ge2$. | Only derivatives of $x^2$ through order two survive in Leibniz's sum, giving $e^x[x^2+2nx+n(n-1)]$.
''')

    section('integral-definitions', 'Integral definitions and accumulation', '5-2-the-definite-integral', r'''
antiderivative | definition | Define an antiderivative of $f$ on an interval. | A differentiable function $F$ with $F'(x)=f(x)$ throughout the interval. The indefinite integral denotes the family of antiderivatives, when one exists.
partition | definition | Define a partition of $[a,b]$ and its mesh. | A finite list $a=x_0<x_1<\cdots<x_n=b$. Its mesh is $\|P\|=\max_i(x_i-x_{i-1})$.
tag | definition | Define a tagged Riemann sum. | Choose $\xi_i\in[x_{i-1},x_i]$ in each part of a partition. The sum is $\sum_{i=1}^n f(\xi_i)(x_i-x_{i-1})$.
riemann | definition | Define the Riemann integral of a bounded function on $[a,b]$. | A number $I$ such that for every $\varepsilon>0$ some $\delta>0$ makes every tagged partition with mesh below $\delta$ satisfy $|\sum_i f(\xi_i)\Delta x_i-I|<\varepsilon$. Write $I=\int_a^b f(x)\,dx$.
upper-lower | definition | Define upper and lower Darboux sums for bounded $f$. | On each subinterval let $M_i=\sup f$ and $m_i=\inf f$. Then $U(f,P)=\sum_i M_i\Delta x_i$ and $L(f,P)=\sum_i m_i\Delta x_i$.
darboux | theorem | State the Darboux criterion for Riemann integrability. | A bounded function on $[a,b]$ is Riemann integrable iff for every $\varepsilon>0$ some partition satisfies $U(f,P)-L(f,P)<\varepsilon$.
orientation | definition | Define reversed and equal integration limits. | For integrable $f$, $\int_b^a f=-\int_a^b f$ and $\int_a^a f=0$.
signed-area | definition | What area does a definite integral measure? | Net signed area: area above the x-axis minus area below it. Total geometric area is $\int_a^b|f(x)|\,dx$ for integrable $f$ and $a<b$.
average | definition | Define the average value of an integrable function on $[a,b]$, $a<b$. | $f_{\mathrm{avg}}=\frac1{b-a}\int_a^b f(x)\,dx$.
accumulation | definition | Define an accumulation function with base point $a$. | $A(x)=\int_a^x f(t)\,dt$. The upper limit varies, and $t$ is a dummy integration variable.
equal-width | definition | Give left, right and midpoint Riemann sums with equal widths. | Let $\Delta x=(b-a)/n$ and $x_i=a+i\Delta x$. Use tags $x_{i-1}$, $x_i$, or $(x_{i-1}+x_i)/2$, respectively, in $\sum_i f(\xi_i)\Delta x$.
distance | theorem | Distinguish displacement from distance traveled. | For continuous velocity $v$ on $[a,b]$, displacement is $\int_a^b v(t)\,dt$ and total distance is $\int_a^b|v(t)|\,dt$.
''')

    section('integral-theorems', 'Integrability and the fundamental theorem', '5-3-the-fundamental-theorem-of-calculus', r'''
continuous | theorem | What basic regularity guarantees Riemann integrability? | Every continuous real-valued function on $[a,b]$ is Riemann integrable there.
monotone | theorem | Are bounded monotone functions Riemann integrable? | Yes. Every monotone real-valued function on a closed bounded interval is bounded and Riemann integrable, even if it has jump discontinuities.
piecewise | theorem | State a finite-discontinuity integrability criterion. | A bounded function on $[a,b]$ that is continuous except at finitely many points is Riemann integrable. Unbounded singularities require a different notion of integral.
linearity | theorem | State linearity of the definite integral. | If $f,g$ are Riemann integrable and $\alpha,\beta\in\mathbb R$, then $\alpha f+\beta g$ is integrable and $\int_a^b(\alpha f+\beta g)=\alpha\int_a^b f+\beta\int_a^b g$.
additivity | theorem | State interval additivity of the definite integral. | If $f$ is integrable on $[a,b]$ and $c\in[a,b]$, then $\int_a^b f=\int_a^c f+\int_c^b f$. With oriented integrals the identity extends to other orderings when all integrals exist.
comparison | theorem | State the comparison theorem for definite integrals. | If $f,g$ are integrable on $[a,b]$, $a<b$, and $f\le g$ throughout, then $\int_a^b f\le\int_a^b g$. In particular $f\ge0$ implies a nonnegative integral.
bounds | theorem | How do pointwise bounds control a definite integral? | If $m\le f(x)\le M$ on $[a,b]$ and $f$ is integrable, then $m(b-a)\le\int_a^b f\le M(b-a)$.
absolute-bound | theorem | State the absolute-value inequality for integrals. | If $f$ is Riemann integrable on $[a,b]$, then $|f|$ is integrable and $|\int_a^b f|\le\int_a^b|f|$.
ftc-one | theorem | State the differentiation part of the fundamental theorem of calculus. | If $f$ is continuous on $[a,b]$ and $A(x)=\int_a^x f(t)\,dt$, then $A'(x)=f(x)$ for $a<x<b$, with the corresponding one-sided endpoint derivatives.
ftc-local | theorem | What if the integrand is integrable but not continuous everywhere? | If $f$ is Riemann integrable on $[a,b]$, its accumulation function $A$ is continuous everywhere on $[a,b]$. At every interior point $c$ where $f$ is continuous, $A'(c)=f(c)$.
ftc-two | theorem | State the evaluation part of the fundamental theorem of calculus. | If $f$ is continuous on $[a,b]$ and $F$ is an antiderivative on an interval containing $[a,b]$, then $\int_a^b f(x)\,dx=F(b)-F(a)$.
net-change | theorem | State the net-change theorem. | If $F\in C^1([a,b])$, then $\int_a^b F'(x)\,dx=F(b)-F(a)$. Accumulated rate of change equals total change in the quantity.
mean-value | theorem | State the mean value theorem for integrals. | If $f$ is continuous on $[a,b]$ with $a<b$, then some $c\in[a,b]$ satisfies $\int_a^b f(x)\,dx=f(c)(b-a)$, so the average value is attained.
variable-bounds | theorem | Differentiate an integral with two variable limits, stating hypotheses. | If $f$ is continuous on an interval containing the values of differentiable $u,v$, then $\frac{d}{dx}\int_{u(x)}^{v(x)}f(t)\,dt=f(v(x))v'(x)-f(u(x))u'(x)$.
substitution | theorem | State the definite-integral substitution theorem. | If $g\in C^1([a,b])$ and $f$ is continuous on an interval containing $g([a,b])$, then $\int_a^b f(g(x))g'(x)\,dx=\int_{g(a)}^{g(b)}f(u)\,du$. Monotonicity of $g$ is not required for this identity.
parts | theorem | State definite integration by parts with hypotheses. | If $u,v\in C^1([a,b])$, then $\int_a^b u(x)v'(x)\,dx=[u(x)v(x)]_a^b-\int_a^b u'(x)v(x)\,dx$.
''')
