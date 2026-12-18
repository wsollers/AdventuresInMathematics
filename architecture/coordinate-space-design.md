# Coordinate space: design

Written 9 December 2026 (evening, New York time) at William's request: "Coordinate space
R1..n. I don't want circularity of imports. I want a vector which is really
just a map of Fin n to type. I want R1...Rn with r1, r2, r3 predeclared. I
want to be able to wrap or unfold topo space or metric. I want vectors to
obey the appropriate math. I think Lean does that at the vector space and
not at the vector, which is just plain old data."

This is a design for review. Nothing here is in `Aim/`, and the Lean below
was **not compiled**: the session that wrote it could not download the Lean
toolchain. William writes the definitions, statements and proofs; the
sketches only show the shape.

It builds on, and does not replace,
[spaces-and-euclidean-notes.md](spaces-and-euclidean-notes.md) (the metric
and topology classes of 7 December) and the vector space plan of 7 December
on the unmerged branch `claude/vector-space-plan` (steps A to J).

## The answer in one paragraph

A vector of `Rⁿ` is a function `Fin n → F`, nothing more. It carries no laws
of its own. The laws live in instances (certificates): "functions into a
vector space form a vector space" gives `Rⁿ` its algebra, and "a product of
topological spaces is a topological space" gives it its topology. A metric
is selected by the bundle `(Rn F n, d)`. The immediate Euclidean goal is
the usual distance and its metric laws. For instance, in the plane the
distance from the origin to (3, 4) is 5. Metric-space theorems about
sequences then apply directly. Pointwise vector algebra on the carrier
is a separate development. The 10 December linear algebra reading introduces
norms computationally. On real coordinates, compute the Euclidean norm
`‖v‖₂ = √(∑ᵢ vᵢ²)` and obtain distance by `d₂(v,w) = ‖v − w‖₂`.
For example, `‖(3,4)‖₂ = 5`. Introduce the abstract normed-space and
inner-product-space interfaces when a theorem needs their laws.
Algebra never imports topology, metric spaces,
analysis or the number-system constructions, so there is no cycle.

William's reading of Lean is right. Mathlib does exactly this: `Fin n → ℝ`
is a bare function type, and the `Module` instance on functions supplies
the vector-space laws. Mathlib's Euclidean space is a wrapper (`WithLp 2`)
around those functions, and in 2025 Mathlib changed that wrapper from a
type synonym into a one-field structure with `toLp` and `ofLp`, because the
synonym let one space's points slip in where another's were expected
("defeq abuse"). The design below follows that later form.

## Four layers

| Layer | What it is | Has laws? | Folder |
| --- | --- | --- | --- |
| 0. Data | `Tuple α n := Fin n → α`, for any type `α` | no | `Aim/Algebra/CoordinateSpace/` |
| 1. Operations | pointwise `+`, `0`, `-`, `•` on functions | no, data only | `Aim/Algebra/Structures/` |
| 2. Structure | `AddCommGroup`, `VectorSpace F V`, and the certificates | yes | `Aim/Algebra/Structures/`, `Aim/Algebra/CoordinateSpace/` |
| 3. Geometry | bundled metrics on `Rⁿ`; product topology as a later comparison | yes | `Aim/Topology/`, `Aim/MetricSpaces/`, `Aim/Analysis/Euclidean/` |

### Layer 0: the vector is a map

```lean
/-- A tuple of `n` entries from `α`: a function from `Fin n` to `α`.
Plain data, with no operations and no laws. -/
abbrev Tuple (α : Type u) (n : Nat) : Type u := Fin n → α

/-- Two tuples are equal when their entries are equal. -/
theorem Tuple.ext {α : Type u} {n : Nat} {v w : Tuple α n}
    (h : ∀ i, v i = w i) : v = w := funext h
```

- `abbrev`, not `def`, because William wants the vector to *be* the map.
  The entry `i` of `v` is `v i`. Anything stated for functions applies to
  tuples with nothing written.
- `α` is any type, not a field. A tuple of points, of sets or of booleans is
  still a tuple. The field appears only at layer 2.
- Small constructors for the low dimensions belong here:
  `Tuple.mk1 a`, `Tuple.mk2 a b`, `Tuple.mk3 a b c`, with the lemmas
  `Tuple.mk2 a b 0 = a` and so on. Lean core has no `![a, b]` notation
  without Mathlib.

### Layer 1: pointwise operations are data

```lean
instance {X : Type u} {K : Type v} [Add K] : Add (X → K) := ⟨fun f g x => f x + g x⟩
instance {X : Type u} {K : Type v} [Zero K] : Zero (X → K) := ⟨fun _ => 0⟩
instance {X : Type u} {K : Type v} [Neg K] : Neg (X → K) := ⟨fun f x => -f x⟩
instance {X : Type u} {F : Type w} {K : Type v} [SMul F K] : SMul F (X → K) :=
  ⟨fun a f x => a • f x⟩
```

- Stated once for every function type `X → K`, as the vector space plan
  recommends. Tuples (`X = Fin n`), sequences (`X = Nat`) and real
  functions all get them.
- They carry no laws. `v + w` on tuples is defined; that it is commutative
  is a theorem, proved at layer 2.
- Each comes with an apply lemma proved by `rfl`: `(v + w) i = v i + w i`.
- This does not reach `Set X`: the project's `Set` is a `def`, not an
  `abbrev` of `X → Prop`, and `Prop` has no `Add` anyway.

### Layer 2: the math lives in the structure

```lean
/-- A vector space over `F`: an abelian group with a scalar multiplication. -/
class VectorSpace (F : Type u) (V : Type v) [Field F] [AddCommGroup V]
    extends SMul F V where
  smul_add : ∀ (a : F) (v w : V), a • (v + w) = a • v + a • w
  add_smul : ∀ (a b : F) (v : V), (a + b) • v = a • v + b • v
  mul_smul : ∀ (a b : F) (v : V), (a * b) • v = a • (b • v)
  one_smul : ∀ v : V, (1 : F) • v = v

-- certificates
instance [AddCommGroup K] : AddCommGroup (X → K)                 -- proofs owed
instance [Field F] : VectorSpace F F                               -- proofs owed
instance [Field F] [AddCommGroup K] [VectorSpace F K] : VectorSpace F (X → K)
```

- `AddCommGroup` already exists in
  [Group.lean](../Aim/Algebra/Structures/Group.lean). `VectorSpace` is step E
  of the vector space plan; whether it is the class above or the two-layer
  `IsVectorSpace` plus `VectorSpace` of that plan is still William's choice.
- Every theorem about vectors is stated for `{V : Type v} [AddCommGroup V]
  [VectorSpace F V]`, not for tuples. It then applies to `Rⁿ`, sequences
  and function spaces with no extra work. Johnston's Theorem 1.1.1 is the
  certificate for tuples.
- Algebra that needs only a field also lives here, in
  `Aim/Algebra/CoordinateSpace/`: the standard basis `e i`, the dot product
  (needs the finite sum, step 3), the cross product on three entries.

### Rⁿ, R¹, R², R³

```lean
/-- Real coordinate space: tuples of `n` elements of a complete ordered field. -/
abbrev Rn (F : Type u) [CompleteOrderedField F] (n : Nat) : Type u := Tuple F n

abbrev R1 (F : Type u) [CompleteOrderedField F] : Type u := Rn F 1
abbrev R2 (F : Type u) [CompleteOrderedField F] : Type u := Rn F 2
abbrev R3 (F : Type u) [CompleteOrderedField F] : Type u := Rn F 3
```

- `F` is a parameter standing for the real numbers. `CompleteOrderedField`
  is the interface in
  [Field.lean](../Aim/Algebra/Structures/Field.lean), so this file imports
  algebra only and never `Aim/NumberSystems/`. A construction of the reals,
  when one exists, is an instance and `Rn ThatType n` just works.
- Do not declare a local `RealNumbers` class here. The earlier attempt did,
  and its name collided with the class of the same name under
  `NumberSystems`, which broke the root build.
- `Rn` is an `abbrev` of `Tuple`, so it inherits layers 1 and 2 for free.
  The `[CompleteOrderedField F]` argument is not used by the body; it is
  there so that `Rn ℚ 2` is rejected and the name means what it says. Work
  that holds over any field (Johnston's `Fⁿ`) is stated for `Tuple F n`.
- Predeclared in `R2` and `R3`: the constructors (`R3.mk x y z`), the
  coordinate names (`v 0`, `v 1`, `v 2`), and `i`, `j`, `k` as
  `e 0`, `e 1`, `e 2`. The cross product is stated for `R3`.
- For `i j : Fin n`, the standard basis vector has entry
  `(e i) j = if i = j then 1 else 0`. Thus in dimension three,
  `e 0` has coordinates `(1, 0, 0)`. The zero vector has entry zero
  at every coordinate.
- In dimension zero, `Fin 0` is empty. There is exactly one tuple, the
  zero vector, and there are no basis vectors. Its max norm is zero.
  In positive dimension the max norm is the largest absolute coordinate.
  The Euclidean and taxicab norms also give zero on the empty tuple
  because the empty sum is zero.
- `R1 F` is not `F`. The line is `F` itself with
  `MetricSpaces.RealLine`. The two are joined later by a theorem: the map
  `fun x => R1.mk x` is an isometry between `F` and `Euclidean F 1`.

### Layer 3: wrapping and unwrapping topology and metric

**Topology needs no wrapper.** One instance, in a new file
`Aim/Topology/TopologicalSpaces/Product.lean`, gives `Fin n → X` the product
topology for any topological space `X`. That file imports
`TopologicalSpace.lean` only, no algebra. Since `F` already has a topology
(through its metric-space instance), `Rn F n` has the standard topology of
`Rⁿ` with nothing declared. Every standard norm on `Rⁿ` gives this same
topology, which is why it is safe to attach to the bare type.

**Several metrics on one carrier.** Use the bundle notation `(X, d)`
when choosing or comparing metrics on the same points. For example, let
`M = (F, d)` and `N = (F, δ)`, with `d(x,y) = |x − y|` and
`δ(x,y) = 2 |x − y|`. For the same points `x y : F`, write
`M.dist x y` and `N.dist x y`. A sequence `u : Nat → F` can likewise
be studied in either space. The same convention gives
`(R2 F, d₂)` and `(R2 F, d∞)` for the Euclidean and max metrics.
In the [bundle design](spaces-and-euclidean-notes.md#a-metric-space-is-the-pair-x-d),
the proposed Lean bundle also carries the proof of the metric laws,
written `⟨X, d, h⟩`. The current Lean class takes the carrier as a parameter.

**Deferred option: named metric wrappers.** Revisit this sketch if a consumer needs an unqualified `dist p q`
for a named coordinate geometry, give its point type a metric instance.
Each wrapper has one field:

```lean
/-- `Rⁿ` with the Euclidean distance. -/
structure Euclidean (F : Type u) [CompleteOrderedField F] (n : Nat) where
  /-- Wrap a plain vector. -/
  ofRn ::
  /-- Unwrap: the plain vector underneath. -/
  toRn : Rn F n

-- algebra is carried across by hand, each law by unwrapping:
instance : AddCommGroup (Euclidean F n)            -- p + q := ofRn (p.toRn + q.toRn)
instance : VectorSpace F (Euclidean F n)
theorem Euclidean.toRn_add (p q : Euclidean F n) : (p + q).toRn = p.toRn + q.toRn := rfl
theorem Euclidean.ext {p q : Euclidean F n} (h : p.toRn = q.toRn) : p = q

noncomputable instance : MetricSpace (Euclidean F n) F where
  dist p q := sqrt (finSum fun i => (p.toRn i - q.toRn i) * (p.toRn i - q.toRn i))
  ...
```

- Same shape for `MaxSpace F n` and `Taxicab F n`. Those two need only
  `[OrderedField F]`, no square root, so they can come first (step 37).
- Wrap is `Euclidean.ofRn v`; unwrap is `p.toRn`. The coordinate `i` of a
  Euclidean point is `p.toRn i`.
- Why sealed and not `def Euclidean F n := Rn F n`: the 7 December test
  found that with a plain synonym a Euclidean point was accepted where a
  max-space point was expected, with no warning, and the distance silently
  changed. Mathlib hit the same problem and sealed `WithLp`. The price is
  that the algebra instances are written out (each law is the law on `Rn`
  after `ext`) and one `toRn` appears in statements. A generic helper
  "transport a vector-space structure along a bijection" would write those
  instances once for all three wrappers, if William wants it.
- Topology of a wrapper: left at the default (the topology of its own
  distance). "All three distances give the product topology" is then a
  theorem to state, not a proof owed inside each instance.

## The import graph

Arrows point from a file to what it imports. No arrow goes up a level.

```
SetTheory
   ↑
Algebra/Structures  (Monoid, Group, Field, + pointwise ops, VectorSpace)
   ↑            ↑
Algebra/Sums    Algebra/CoordinateSpace  (Tuple, certificates, Rn, R1–R3, basis, dot, cross)
                       ↑
Topology/TopologicalSpaces/TopologicalSpace ← Topology/TopologicalSpaces/Product (Fin n → X)
   ↑                                              ↑
MetricSpaces/Spaces/MetricSpaces                  │
   ↑                                              │
MetricSpaces/Spaces/Tuples  (MaxSpace, Taxicab) ──┘ also imports CoordinateSpace
   ↑
Analysis/Euclidean  (Euclidean, needs sqrt)
```

The rule: `Aim/Algebra/` imports only `SetTheory`, `OrderTheory` and itself.
It never imports `Topology`, `MetricSpaces`, `Analysis` or `NumberSystems`.
`Product.lean` imports no algebra. Each later folder may import earlier ones.
Today `Aim/Topology/` already imports some of `Aim/Algebra/` (numerals,
ordered-field lemmas), which fits the rule.

## Order of work

Numbers and letters refer to the existing lists, so nothing renumbers.

| # | What William writes | Needs |
| --- | --- | --- |
| 2 | `Tuple`, `ext`, `mk1` to `mk3` and their lemmas | nothing |
| 1′ | pointwise `+ 0 - •` on functions, apply lemmas | nothing |
| A, B, E | the field is an `AddCommGroup`; `VectorSpace` | nothing new |
| F (= 8) | certificates: `F` over itself, `X → K`, so tuples (Johnston 1.1.1, 1.1.2) | E, 2 |
| R | `Rn`, `R1` to `R3`, constructors, `e i`, `i j k` | F |
| 3, 15 | finite sum; dot product | 2 |
| P | product topology on `Fin n → X` | topology class |
| 37 | Max and taxicab metric bundles | absolute value, finite maxima and sums |
| 47 | Euclidean metric bundle | coordinates, finite sums, square root, Euclidean triangle inequality (step 46) |
| 48 | cross product on `R3` (Hirst) | 15 |

## Choices for William

1. Should `Rn` require `[CompleteOrderedField F]` (recommended, so the name
   means the reals), or any field?
2. If a later consumer needs metric-specific point types, revisit sealed wrappers.
3. Pointwise operations for every function type (recommended, gives
   sequences and function spaces for free) or for `Tuple` only?
4. The names `Euclidean`, `MaxSpace`, `Taxicab`, `ofRn`, `toRn`.
