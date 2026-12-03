"""Generate independently reviewable Riemann integration reference cards."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
groups = []


def group(slug, title, text, kind='theorem'):
    stage = 200 + len(groups)
    cards = []
    for line in text.strip().splitlines():
        key, front, back = line.split(' | ')
        cards.append(dict(
            id=f'aim.integrals.{slug}.{key}', type=kind, stage=stage,
            topic=title, difficulty='foundation', front=front, back=back,
            explanation='Real-valued Riemann integration on finite closed intervals. Include all stated hypotheses.',
            source={'note': 'Original reference card; not a claim of formal Lean verification.'},
            prerequisites=[], tags=['integrals', slug]))
    groups.append(dict(slug=slug, title=title, stage=stage, cards=cards))


group('riemann-sums', 'Partitions and Riemann sums', r'''
width | Divide $[a,b]$, $a<b$, into $n$ equal parts. What are $\Delta x$ and $x_i$? | $\Delta x=(b-a)/n$ and $x_i=a+i\Delta x$, for $i=0,\ldots,n$.
tagged | Write a Riemann sum for a partition $a=x_0<\cdots<x_n=b$ with tags $\xi_i$. | $\sum_{i=1}^n f(\xi_i)\Delta x_i$, where $\Delta x_i=x_i-x_{i-1}$ and $\xi_i\in[x_{i-1},x_i]$.
left | Write the equal-width left-endpoint sum for $f$ on $[a,b]$. | $L_n=\Delta x\sum_{i=0}^{n-1}f(a+i\Delta x)$, where $\Delta x=(b-a)/n$.
right | Write the equal-width right-endpoint sum for $f$ on $[a,b]$. | $R_n=\Delta x\sum_{i=1}^{n}f(a+i\Delta x)$, where $\Delta x=(b-a)/n$.
midpoint | Write the equal-width midpoint sum for $f$ on $[a,b]$. | $M_n=\Delta x\sum_{i=1}^n f(a+(i-\tfrac12)\Delta x)$, where $\Delta x=(b-a)/n$.
mesh | What measures the fineness of a partition, and why is the number of pieces insufficient? | The mesh $\|P\|=\max_i\Delta x_i$. The number of pieces can grow while one interval stays large; convergence requires the mesh to tend to zero.
increasing | For increasing $f$ on $[a,b]$, how do left and right sums bound the integral? | $L_n\le\int_a^b f(x)\,dx\le R_n$.
decreasing | For decreasing $f$ on $[a,b]$, how do left and right sums bound the integral? | $R_n\le\int_a^b f(x)\,dx\le L_n$.
gap | For equal widths, simplify $R_n-L_n$. | $R_n-L_n=\frac{b-a}{n}(f(b)-f(a))$, by cancellation of the interior terms.
signed | What does a Riemann-sum rectangle contribute when its sampled height is negative? | A negative term $f(\xi_i)\Delta x_i$; the sum approximates signed accumulation.
''')

group('definite-riemann', 'Definite Riemann integrals', r'''
definition | State the tagged-sum definition of $\int_a^b f(x)\,dx=I$ for bounded $f$ and $a<b$. | For every $\varepsilon>0$ there is $\delta>0$ such that every partition with $\|P\|<\delta$ and every choice of tags satisfies $\left|\sum_i f(\xi_i)\Delta x_i-I\right|<\varepsilon$.
all-tags | Why must the Riemann integral definition cover every sufficiently fine partition and every tag choice? | One chosen sequence of sums may converge even for a nonintegrable function. The integral must be independent of the sampling choices.
continuous | What guarantees Riemann integrability for a continuous function on $[a,b]$? | Every real continuous function on a finite closed interval is bounded and Riemann integrable.
monotone | Is a real monotone function on $[a,b]$ Riemann integrable? | Yes. Monotonicity on the closed interval ensures boundedness and Riemann integrability, even with jump discontinuities.
finite-jumps | Is a bounded function on $[a,b]$ with only finitely many discontinuities Riemann integrable? | Yes; finitely many discontinuities do not prevent Riemann integrability.
darboux | State the Darboux criterion for bounded $f$ on $[a,b]$. | $f$ is Riemann integrable exactly when for every $\varepsilon>0$ some partition $P$ satisfies $U(f,P)-L(f,P)<\varepsilon$, using subinterval suprema and infima.
nonintegrable | Why is the function equal to $1$ on rationals and $0$ on irrationals not Riemann integrable on $[0,1]$? | Every nondegenerate subinterval contains both kinds of points. Every lower sum is $0$ and every upper sum is $1$.
net-area | How do signed integral and total geometric area differ for continuous $f$ on $[a,b]$? | Signed integral is $\int_a^b f(x)\,dx$; total area between graph and axis is $\int_a^b |f(x)|\,dx$.
ftc | How does an antiderivative evaluate a definite integral of continuous $f$? | If $F'=f$ on $[a,b]$, then $\int_a^b f(x)\,dx=F(b)-F(a)$. No arbitrary integration constant remains.
''')

group('integral-algebra', 'Integral algebra and bounds', r'''
linear | State linearity for Riemann-integrable $f,g$ on $[a,b]$ and constants $\alpha,\beta$. | $\int_a^b(\alpha f+\beta g)\,dx=\alpha\int_a^b f\,dx+\beta\int_a^b g\,dx$.
constant | Evaluate the integral of a constant $c$ on $[a,b]$. | $\int_a^b c\,dx=c(b-a)$.
zero-width | What is $\int_a^a f(x)\,dx$? | $0$, by the zero-interval convention.
reverse | What happens when the integration limits are reversed? | $\int_b^a f(x)\,dx=-\int_a^b f(x)\,dx$, for integrable $f$.
split | State interval additivity for integrable $f$ on $[a,b]$ and $c\in[a,b]$. | $\int_a^b f(x)\,dx=\int_a^c f(x)\,dx+\int_c^b f(x)\,dx$.
comparison | If integrable $f\le g$ on $[a,b]$ with $a\le b$, compare their integrals. | $\int_a^b f(x)\,dx\le\int_a^b g(x)\,dx$.
bounds | If $m\le f(x)\le M$ on $[a,b]$, $a<b$, and $f$ is integrable, bound its integral. | $m(b-a)\le\int_a^b f(x)\,dx\le M(b-a)$.
absolute | State the integral triangle inequality for Riemann-integrable $f$, $a\le b$. | $|f|$ is integrable and $\left|\int_a^b f(x)\,dx\right|\le\int_a^b |f(x)|\,dx$.
product | Does the integral of a product equal the product of integrals? | Generally no. On $[0,1]$, $\int_0^1 x^2\,dx=1/3$, whereas $(\int_0^1 x\,dx)^2=1/4$.
quotient | Can a quotient of functions generally be integrated as a quotient of their integrals? | No. On $[0,1]$, $\int_0^1 x/(1+x)\,dx=1-\ln 2$, whereas $(\int_0^1 x\,dx)/(\int_0^1(1+x)\,dx)=1/3$.
average | Define the average value of integrable $f$ on $[a,b]$, $a<b$. | $f_{\mathrm{avg}}=\frac{1}{b-a}\int_a^b f(x)\,dx$.
substitution | State definite substitution for continuous $f$ and continuously differentiable $g$ on $[a,b]$, with $f$ defined on an interval containing the image of $g$. | $\int_a^b f(g(x))g'(x)\,dx=\int_{g(a)}^{g(b)}f(u)\,du$. Transform the bounds along with the variable.
parts | State definite integration by parts for continuously differentiable $u,v$ on $[a,b]$. | $\int_a^b u(x)v'(x)\,dx=[u(x)v(x)]_a^b-\int_a^b u'(x)v(x)\,dx$.
''')

group('sum-limits', 'Limits of sums as integrals', r'''
unit | Convert $\lim_{n\to\infty}\frac1n\sum_{i=1}^n f(i/n)$ to an integral, assuming $f$ is Riemann integrable on $[0,1]$. | $\int_0^1 f(x)\,dx$; the width is $1/n$ and the right endpoints are $i/n$.
general | Write $\int_a^b f(x)\,dx$ as a right-endpoint sum limit for integrable $f$ and $a<b$. | $\lim_{n\to\infty}\frac{b-a}{n}\sum_{i=1}^n f\left(a+\frac{(b-a)i}{n}\right)$.
missing-width | For integrable $f$ on $[a,b]$, $a<b$, what is $\lim_{n\to\infty}\frac1n\sum_{i=1}^n f(a+(b-a)i/n)$? | $\frac1{b-a}\int_a^b f(x)\,dx$. The coefficient $1/n$ is the interval width divided by $b-a$.
rewrite | What is the key first step in converting a sum limit to a definite integral? | Rewrite each term as $f(x_i)\Delta x$, identify the interval and sample points, and check integrability. Factor powers of $n$ before taking the limit.
squares | Evaluate $\lim_{n\to\infty}\frac1{n^3}\sum_{i=1}^n i^2$ using an integral. | $\frac1n\sum_{i=1}^n(i/n)^2\to\int_0^1 x^2\,dx=1/3$.
reciprocal | Evaluate $\lim_{n\to\infty}\sum_{i=1}^n\frac1{n+i}$. | Rewrite as $\frac1n\sum_{i=1}^n\frac1{1+i/n}\to\int_0^1\frac{dx}{1+x}=\ln 2$.
rational | Evaluate $\lim_{n\to\infty}\sum_{i=1}^n\frac{n}{n^2+i^2}$. | $\frac1n\sum_{i=1}^n\frac1{1+(i/n)^2}\to\int_0^1\frac{dx}{1+x^2}=\pi/4$.
root | Evaluate $\lim_{n\to\infty}\frac1{n^{3/2}}\sum_{i=1}^n\sqrt i$. | $\frac1n\sum_{i=1}^n\sqrt{i/n}\to\int_0^1\sqrt{x}\,dx=2/3$.
shifted | Evaluate $\lim_{n\to\infty}\frac2n\sum_{i=1}^n(1+2i/n)^2$. | It is $\int_1^3 x^2\,dx=(27-1)/3=26/3$.
average-shifted | Evaluate $\lim_{n\to\infty}\frac1n\sum_{i=1}^n(1+2i/n)^2$. | It is $\tfrac12\int_1^3 x^2\,dx=13/3$. The interval width is $2/n$.
sine | Evaluate $\lim_{n\to\infty}\frac\pi n\sum_{i=1}^n\sin(\pi i/n)$. | $\int_0^\pi\sin x\,dx=2$ (angles in radians).
midpoint | Evaluate $\lim_{n\to\infty}\frac1n\sum_{i=1}^n((i-\tfrac12)/n)^2$. | These are midpoint sums for $\int_0^1 x^2\,dx=1/3$.
''')

group('worked-integrals', 'Worked sums and integral algebra', r'''
right | Compute the right sum for $f(x)=x^2$ on $[0,2]$ with $n=4$. | $\Delta x=1/2$ and $R_4=\tfrac12[(1/2)^2+1^2+(3/2)^2+2^2]=15/4$.
left | Compute the left sum for $f(x)=x^2$ on $[0,2]$ with $n=4$. | $L_4=\tfrac12[0^2+(1/2)^2+1^2+(3/2)^2]=7/4$.
midpoint | Compute the midpoint sum for $f(x)=x^2$ on $[0,2]$ with $n=4$. | $M_4=\tfrac12[(1/4)^2+(3/4)^2+(5/4)^2+(7/4)^2]=21/8$.
linear | If $\int_0^2 f=3$ and $\int_0^2 g=-1$, evaluate $\int_0^2(2f-3g+4)$. Assume integrability. | $2(3)-3(-1)+4(2-0)=17$.
split | If $\int_1^5 f=9$ and $\int_1^3 f=4$, evaluate $\int_5^3 f$. Assume integrability. | $\int_3^5 f=9-4=5$, so $\int_5^3 f=-5$.
area | Compute the signed integral and total area for $f(x)=x$ on $[-1,1]$. | $\int_{-1}^1 x\,dx=0$, while $\int_{-1}^1 |x|\,dx=1$.
average | Find the average value of $x^2$ on $[0,2]$. | $\frac12\int_0^2 x^2\,dx=\frac12\cdot\frac83=4/3$.
''', kind='example')


def write(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


cards, stages, levels = [], [], []
for g in groups:
    ids = [c['id'] for c in g['cards']]
    write(g['slug'] + '.json', g['cards'])
    stages.append(dict(stage=g['stage'], title=g['title'], file=g['slug'] + '.json', card_ids=ids))
    levels.append(dict(id='integrals-' + g['slug'], title=g['title'], requires=[], card_ids=ids))
    cards.extend(g['cards'])
write('manifest.json', dict(version=1, title='Riemann integrals and sums', stages=stages,
                           cards=[{k: c[k] for k in ['id', 'stage', 'topic', 'type']} for c in cards]))
write('unlock-levels.json', dict(version=1, policy='manual-unlock',
                                default_unlocked=[l['id'] for l in levels], levels=levels))
print(f'Generated {len(cards)} cards in {len(groups)} topics.')
