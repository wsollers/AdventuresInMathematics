# From the real line to curves, surfaces and manifolds

Learning plan for [ANA-001](../TODO.md#ana-001--light-metric-topology-then-analysis-concrete-linear-algebra-and-ode),
25 December 2026. We have studied sequences and derivatives before. This
time we ask which parts of each definition survive when we change the
space in which the terms of a sequence or the values of a function live.

**How can a circle be flat and still bend?** A short arc, measured along
the circle, has the geometry of an interval. Viewed in the plane, its
tangent changes direction. We will learn to measure both effects, then
ask the same question about a cylinder and a sphere.

| Object of study | Local coordinates | First examples | What we want to explain |
| --- | --- | --- | --- |
| A curve | One real number | Line, circle, parabola, helix | How fast does the tangent turn per unit of length? |
| A surface | Two real numbers | Plane, cylinder, sphere, saddle | Which kinds of bending can we detect by measuring within the surface? |
| A 3-manifold | Three real numbers | Euclidean 3-space, the 3-sphere | How can curvature depend on a plane through a point? |
| An $n$-manifold | $n$ real numbers | Open subsets of $\mathbb R^n$, spheres, products | Which definitions work in every dimension? |

The number of local coordinates gives the **dimension of the manifold**.
A helix in $\mathbb R^3$ still takes one parameter. We can borrow two or
three coordinates for its position before studying functions of several
independent variables.

## 1. Build point-set topology on the real line

Start after sets, functions and relations. Use the properties of a complete
ordered field as needed. The construction of the real numbers can come later.

1. Study bounds, extrema, suprema and infima. Define intervals by the
   points they contain between any two of their elements.
2. Introduce distance by absolute difference. Identify the ball $B(x,r)$
   with $(x-r,x+r)$ for $r>0$. Use balls to define open sets.
3. Check the topology axioms for these open sets. Study neighbourhoods,
   relative openness, closed sets, interior, closure and boundary.
   Compare $[0,1)$ as a subset of $\mathbb R$ and of $[0,1]$.
4. Use intervals with rational endpoints for a countable basis. Separate
   distinct points by disjoint neighbourhoods. Give these properties their
   names, second countability and the Hausdorff property.
5. Study continuity by inverse images of open sets, homeomorphisms,
   connectedness and compactness by open covers. Work through §2
   alongside this step and compare the two tests for compactness on the line.

**First goals.** Characterize the connected subsets of $\mathbb R$ as
intervals. Explain where completeness enters the argument. Prove
Heine–Borel on the line and identify the step that fails over $\mathbb Q$.

**Read** John Hunter, [Chapter 5](https://www.math.ucdavis.edu/~hunter/intro_analysis_pdf/ch5.pdf),
§§5.1–5.4, especially Theorem 5.63. Use Abbott, *Understanding Analysis*,
Chapter 3 for examples and Sutherland, *Introduction to Metric and
Topological Spaces*, Chapters 5–9, 12–13 for the general definitions.

## 2. Keep the sequence and change the structure on its values

Begin with $a:\mathbb N\to X$. Even when $X$ is just a set, we can study
the range, tails, subsequences, eventual equality, periodicity and what
happens infinitely often. Order on $X$ lets us ask about monotonicity and
order bounds.

| Setting | What must eventually hold for $a_n\to p$? |
| --- | --- |
| Real line | For each $\varepsilon>0$, the absolute difference between $a_n$ and $p$ is less than $\varepsilon$. |
| Metric space | For each $\varepsilon>0$, $d(a_n,p)<\varepsilon$. |
| Topological space | For each neighbourhood $U$ of $p$, $a_n\in U$. |
| Manifold, in a chart $(U,\varphi)$ about $p$ | The terms lie in $U$, and their coordinates converge to $\varphi(p)$. |

**Questions to settle.** When the distance on the line is absolute
difference and the topology comes from the distance, why do the first
three tests agree? Why does Hausdorff separation give uniqueness of
limits? Why does a countable neighbourhood basis at each point let us
test closure and continuity with sequences? Revisit the last row in §3.

Keep the Cauchy condition separate. It compares two terms late in the
sequence. Try $a_n=1/(n+1)$ on $(0,1]$ with the two distances
$d(x,y)=|x-y|$ and $\rho(x,y)=|1/x-1/y|$. Check that they induce the
same topology. Is the sequence Cauchy for both? Does it converge in this
space? Return to completeness and to the difference between compactness
and sequential compactness in general topology.

**Read** Abbott, Chapter 2, especially §2.6. Compare the two Cauchy
definitions linked [below](#where-this-meets-the-project).

## 3. Build a curve from an interval

A **topological 1-manifold without boundary** is a Hausdorff,
second-countable space in which every point has an open neighbourhood
homeomorphic to an open interval. Such a homeomorphism is a chart.
A family of charts covering the space is an atlas.

Use the quotient map $q:[0,1]\to C=[0,1]/(0\sim1)$. Define the topology
on $C$ by inverse images under $q$. We can study this circle before drawing
it in a plane.

1. Make a chart away from the joined endpoints. For the second chart,
   choose $0<\delta<1/2$ and give the arc around the join coordinates in
   $(-\delta,\delta)$. Use $t$ near $0$ and $t-1$ near $1$. Check the
   chart at the point with two representatives.
2. Write the coordinate changes on **both** pieces of the overlap. Check
   that convergence in one chart agrees with convergence in another.
3. For $n\geq 1$, alternate between $1/n$ for even $n$ and $1-1/n$ for
   odd $n$. Compare convergence in $[0,1]$ with convergence after applying
   $q$. Use the chart at the join to explain what happened.
4. Check the three manifold conditions on $C$. Contrast it with two copies
   of the line joined by identifying corresponding points for $x>0$.
   What goes wrong at the two origins?

**Goal.** Understand why every nonempty connected Hausdorff, second-countable
1-manifold without boundary is homeomorphic to either the circle or the
line. Work through the compact case first. Then study the noncompact case,
components, and what changes when boundary charts are allowed.

**Read** Adams and Franzosa, *Introduction to Topology*, §14.1, pp. 442–443
for the statement. Hatcher, *Notes on Introductory Point-Set Topology*,
pp. 40–42 and 47–49, gives the quotient construction in general, a proof
of the compact case and a sketch of the noncompact case. Hatcher omits
second countability from his definition and adds a countable cover in the
noncompact argument. Use Starbird and Su, *Topology Through Inquiry*,
Exercises 11.5–11.6 to test the classification.

## 4. Revisit the derivative in local coordinates

Start with the difference quotient. Interpret $h\mapsto f'(a)h$ as the
linear approximation to the change in $f$ at $a$. Then compare the
coordinates $x$ and $x^3$ on the same real line. What happens to the
inverse coordinate change at zero? Require the changes of coordinates on
overlaps to be smooth in both directions. This gives us a smooth atlas.

For a map $f:M\to N$ between smooth curves, use charts $\varphi$ at $p$
and $\psi$ at $f(p)$. Differentiate $\psi\circ f\circ\varphi^{-1}$ where
it is defined. Use the chain rule to track what happens to the numerical
derivative under a change of either chart. Develop tangent vectors as
velocities of paths and interpret the differential
$df_p:T_pM\to T_{f(p)}N$ as a map of tangent lines.

**Goal.** Use the circle charts from §3 to describe a smooth path through
the join and its velocity there. Compare a change of coordinates with a
change in the speed at which the path is traversed.

**Read** Lee, *Introduction to Smooth Manifolds*, Chapter 1, especially
Example 1.23, then the parts of Chapters 2–3 on smooth maps, differentials
and velocities. Gross and Meinrenken, *Manifolds, Vector Fields, and
Differential Forms*, §3.5, Exercise 48, revisits the cubic example.

## 5. Measure the curvature of a curve

Distinguish the abstract 1-manifold, a map $\gamma:I\to\mathbb R^m$ from
an interval, and its image. A regular parametrized curve has nonzero
velocity. It can still cross itself. Compare a figure eight at its crossing
with the two separate parameter values that take us there. What extra
condition does an embedding impose?

**On the line.** A regular curve taking values in $\mathbb R$ has locally
constant unit tangent and zero curvature. More generally every Riemannian
1-manifold is intrinsically flat. In a local coordinate $t$ its metric
has the form $g(t)\,dt^2$ with $g(t)>0$. Study how the arc length
coordinate $ds=\sqrt{g(t)}\,dt$ makes the metric $ds^2$. This is a local
statement. A circle still has a total length and a different topology
from the line.

**In the plane.** Use one real parameter and differentiate each component.
Add the dot product, norm and integration for length. For a regular
twice continuously differentiable curve, study speed, unit tangent and
curvature in that order.

$$
v(t)=\|\gamma'(t)\|,\qquad
s(t)=\int_{t_0}^{t}v(u)\,du,\qquad
T(t)=\frac{\gamma'(t)}{v(t)},\qquad
\kappa=\left\|\frac{dT}{ds}\right\|.
$$

| Investigation | Question to answer |
| --- | --- |
| Straight path $\gamma(t)=(t+t^3,0)$ | Can acceleration be nonzero while curvature is zero? |
| Circle $\gamma(t)=(r\cos t,r\sin t)$, $r>0$ | Why is its plane curvature $1/r$ even though its intrinsic curvature vanishes? |
| Graph $\gamma(t)=(t,f(t))$ | How does $f''$ contribute to curvature? Where does the slope enter? Try $f(t)=t^2$. |
| Helix $\gamma(t)=(\cos t,\sin t,t)$ | What does torsion detect that curvature alone misses? |

**Goal.** Explain why a regular change of parameter preserves unsigned
curvature. Connect the quotient circle to the round circle by sending
$q(t)$ to $(r\cos(2\pi t),r\sin(2\pi t))$. Identify exactly where the
choice of radius enters the geometry.

**Read** Tapp, *Differential Geometry of Curves and Surfaces*, Chapter 1,
§§1–7 and Exercise 1.35. Use Shifrin, *A First Course in Curves and
Surfaces*, Chapter 1, §§1–2 for arc length and the Frenet frame. Lee,
Chapter 13, Problem 13-6, asks about intrinsic flatness in dimension one.

## 6. Move to two independent variables

Develop point-set topology on $\mathbb R^2$ with balls and open rectangles.
Recheck convergence by coordinates, compactness, connectedness and the
effect of deleting one point. Identify the arguments on the line that
used its order. Then add partial derivatives, the total derivative as a
linear map, the chain rule in coordinates and regular surface patches.

Study a surface first through curves drawn on it. Their velocities give
tangent directions. Use the first fundamental form to measure lengths and
angles. Resolve the acceleration of a unit-speed curve into parts tangent
and normal to the surface. Study geodesics, normal curvature, the second
fundamental form, principal curvatures and Gaussian curvature.

**Goal.** Follow a horizontal circle on a cylinder. How can it bend in
space and become a straight line when the cylinder is unrolled? Compare
the plane and cylinder, both with Gaussian curvature zero, with a round
sphere of radius $r$ with Gaussian curvature $1/r^2$. Study Gauss's
Theorema Egregium to understand why local isometries preserve Gaussian
curvature. Return to topology through Gauss–Bonnet.

**Read** Tapp, Chapters 3–5, and Shifrin, Chapters 2–3, especially the
opening section of Chapter 3 on holonomy and Gauss–Bonnet.

## 7. Beyond surfaces

Use $\mathbb R^3$ and the 3-sphere in $\mathbb R^4$ to separate intrinsic
and ambient dimension once more. Then let the chart dimension be $n$.
Revisit smooth maps, tangent spaces and the differential. Introduce a
Riemannian metric, covariant differentiation, parallel transport and the
curvature tensor. Study sectional curvature by choosing a two-dimensional
plane in a tangent space. Why is there no such plane in dimension one,
exactly one in dimension two, and a choice in dimension three?

**Read later** Lee, Chapters 3 and 13, then Petersen, *Riemannian Geometry*,
beginning with Chapter 1. These are directions for further study.

## Where this meets the project

The [earlier design notes](spaces-and-euclidean-notes.md) cover the
coordinate spaces and metrics. The first pass on the
[real line](../Aim/Analysis/RealLine/RealLineAggregator.lean) keeps its
existing import boundary. The later comparisons are learning goals.

- [Sequences](../Aim/Analysis/Sequences/Sequences.lean) and
  [metric sequences](../Aim/MetricSpaces/Sequence/Sequence.lean) both
  abbreviate functions from the project's natural numbers into a type.
- The [absolute-value](../Aim/Analysis/Sequences/CauchySequences.lean) and
  [metric](../Aim/MetricSpaces/Sequence/CauchySequence.lean) Cauchy
  conditions have separate definitions. Compare them on the real line.
- The [topology interface](../Aim/Topology/Topology/Topology.lean) and
  [differentiation outline](../Aim/Analysis/Derivative.lean) are starting
  points. This guide records a study order. The questions are learner
  exercises and carry no claim of a Lean proof.
