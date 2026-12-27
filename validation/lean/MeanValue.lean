import Aim.Algebra.Theorems.OrderedField.OrderedFieldAggregator
import Aim.OrderTheory.Intervals
import Aim.Relations.Functions.Interface.Function

/-!
# Mean value theorem, with two representations of a function

Standalone comparison. Run from the repository root with
`lake env lean validation/lean/MeanValue.lean`.

The two public theorems use the same order-topology definitions. Continuity
is relative to the closed interval. Differentiability is required only at
interior points and uses the punctured limit of difference quotients.
Each proof finds a point where that limit is the slope of the chord.

The common lemmas below concern scalars, neighborhoods and relations.
The native and bundled arguments are independent of one another.
-/

set_option autoImplicit false
namespace Aim

universe u

section LocalOrder
variable {R : Type u} [OrderedField R]

/-- A property holds throughout some open interval about x. -/
def MVTNear (x : R) (P : R → Prop) : Prop :=
  ∃ l r : R, l < x ∧ x < r ∧ ∀ y : R, l < y → y < r → P y

private theorem mvtBoth {x : R} {P Q : R → Prop}
    (hp : MVTNear x P) (hq : MVTNear x Q) :
    MVTNear x (fun y => P y ∧ Q y) := by
  obtain ⟨l, r, hl, hr, h⟩ := hp
  obtain ⟨s, t, hs, ht, k⟩ := hq
  have left : ∃ v, v < x ∧ l ≤ v ∧ s ≤ v := by
    rcases le_total l s with w | w
    · exact ⟨s, hs, w, le_refl _⟩
    · exact ⟨l, hl, le_refl _, w⟩
  have right : ∃ v, x < v ∧ v ≤ r ∧ v ≤ t := by
    rcases le_total r t with w | w
    · exact ⟨r, hr, le_refl _, w⟩
    · exact ⟨t, ht, w, le_refl _⟩
  obtain ⟨i, hi, li, si⟩ := left
  obtain ⟨j, hj, jr, jt⟩ := right
  exact ⟨i, j, hi, hj, fun y iy yj =>
    ⟨h y (lt_of_le_of_lt li iy) (lt_of_lt_of_le yj jr),
     k y (lt_of_le_of_lt si iy) (lt_of_lt_of_le yj jt)⟩⟩

private theorem mvtMapNear {x : R} {P Q : R → Prop}
    (hp : MVTNear x P) (h : ∀ y, P y → Q y) : MVTNear x Q := by
  obtain ⟨l, r, hl, hr, k⟩ := hp
  exact ⟨l, r, hl, hr, fun y ly yr => h y (k y ly yr)⟩

-- Use the field axioms directly so no exercise on division is needed.
private theorem mvtBetween {a b : R} (h : a < b) : ∃ c, a < c ∧ c < b := by
  have hp : (0 : R) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  let c := (a + b) / (1 + 1)
  have hc : c * (1 + 1) = a + b := div_mul_cancel₀ _ _ (ne_of_gt hp)
  refine ⟨c, lt_of_mul_lt_mul_right ?_ (le_of_lt hp),
    lt_of_mul_lt_mul_right ?_ (le_of_lt hp)⟩
  · rw [hc, mul_add, mul_one]
    exact add_lt_add_right h a
  · rw [hc, mul_add, mul_one]
    exact add_lt_add_left h b

-- Multiplication by a constant preserves strict bounds locally.
private theorem mvtLinear {x m l r : R} (hl : l < m * x) (hr : m * x < r) :
    MVTNear x (fun y => l < m * y ∧ m * y < r) := by
  rcases lt_trichotomy m 0 with hn | hz | hp
  · have eq (v : R) : m * (v / m) = v := by
      rw [mul_comm, div_mul_cancel₀ _ _ (ne_of_lt hn)]
    have rev {s t : R} (h : m * s < m * t) : t < s := by
      apply lt_of_not_ge
      intro w
      exact not_lt_of_ge (mul_le_mul_of_nonpos_left w (le_of_lt hn)) h
    refine ⟨r / m, l / m, rev ?_, rev ?_, ?_⟩
    · rwa [eq]
    · rwa [eq]
    · intro y hy ky
      have h := mul_lt_mul_of_neg_left ky hn
      have k := mul_lt_mul_of_neg_left hy hn
      rw [eq] at h k
      exact ⟨h, k⟩
  · subst m
    rw [zero_mul] at hl hr
    refine ⟨x - 1, x + 1, sub_lt_self _ zero_lt_one, lt_add_one _, ?_⟩
    intro y _ _
    rw [zero_mul]
    exact ⟨hl, hr⟩
  · have eq (v : R) : m * (v / m) = v := by
      rw [mul_comm, div_mul_cancel₀ _ _ (ne_of_gt hp)]
    refine ⟨l / m, r / m, lt_of_mul_lt_mul_left ?_ (le_of_lt hp),
      lt_of_mul_lt_mul_left ?_ (le_of_lt hp), ?_⟩
    · rwa [eq]
    · rwa [eq]
    · intro y hy ky
      have h := mul_lt_mul_of_pos_left hy hp
      have k := mul_lt_mul_of_pos_left ky hp
      rw [eq] at h k
      exact ⟨h, k⟩

-- Moving the linear term across a strict comparison of two heights.
private theorem mvtSwap (a b c d : R) :
    a - b < c - d ↔ a - c < b - d := by
  rw [← add_lt_add_iff_right b, sub_add_cancel,
    ← add_lt_add_iff_right d]
  rw [add_assoc, add_comm b d, ← add_assoc, sub_add_cancel]
  rw [← add_lt_add_iff_right c (b := a - c) (c := b - d), sub_add_cancel,
    ← add_lt_add_iff_right d (b := a)]
  rw [add_assoc, add_comm c d, ← add_assoc, sub_add_cancel, add_comm c b]

end LocalOrder

section ClosedInterval
variable {R : Type u} [SetModel R] [CompleteOrderedField R] {a b : R}

/- Compactness in the form used by both proofs. Suppose every point has
a neighborhood strictly beaten by some point of the interval. Two such
bounds can be merged by keeping the better one. Take the supremum of the
initial segments beaten by a single point. A neighborhood of the supremum
extends the segment, or covers the last endpoint. Both are impossible. -/
private theorem mvtNoImprovement (hab : a < b) (beats : R → R → Prop)
    (irrefl : ∀ x, ¬ beats x x)
    (merge : ∀ u v, (∀ z, beats z u → beats z v) ∨ (∀ z, beats z v → beats z u))
    (improve : ∀ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b,
      MVTNear x (fun z => z ∈ Set.Icc a b → beats z y)) : False := by
  let S : Set R := {t | t ∈ Set.Icc a b ∧
    ∃ u ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, z ≤ t → beats z u}
  have ha := Set.mem_Icc_iff.mpr ⟨le_refl a, le_of_lt hab⟩
  have hb := Set.mem_Icc_iff.mpr ⟨le_of_lt hab, le_refl b⟩
  have start : a ∈ S := by
    obtain ⟨u, hu, l, r, hl, hr, h⟩ := improve a ha
    refine Set.mem_setOf_iff.mpr ⟨ha, u, hu, ?_⟩
    intro z hz hza
    exact h z (lt_of_lt_of_le hl (Set.mem_Icc_iff.mp hz).1) (lt_of_le_of_lt hza hr) hz
  have bound : IsUpperBound S b := by
    intro t ht
    exact (Set.mem_Icc_iff.mp (Set.mem_setOf_iff.mp ht).1).2
  obtain ⟨s, hs⟩ := IsOrderComplete.exists_isLeastUpperBound S ⟨a, start⟩ ⟨b, bound⟩
  have top : IsUpperBound S s := mem_upperBounds_iff.mp (IsLUB.mem_upperBounds hs)
  have sb := IsLUB.le_of_mem_upperBounds hs (mem_upperBounds_iff.mpr bound)
  have as' := top a start
  obtain ⟨v, hv, l, r, hl, hr, h⟩ :=
    improve s (Set.mem_Icc_iff.mpr ⟨as', sb⟩)
  obtain ⟨t, ht, hlt⟩ := exists_mem_gt_of_lt_isLUB hl hs
  obtain ⟨_, u, hu, k⟩ := Set.mem_setOf_iff.mp ht
  have extend (w : R) (hw : w ∈ Set.Icc a b) (wr : w < r) : w ∈ S := by
    refine Set.mem_setOf_iff.mpr ⟨hw, ?_⟩
    rcases merge u v with uv | vu
    · refine ⟨v, hv, ?_⟩
      intro z hz zw
      rcases le_or_gt z t with zt | tz
      · exact uv z (k z hz zt)
      · exact h z (lt_trans hlt tz) (lt_of_le_of_lt zw wr) hz
    · refine ⟨u, hu, ?_⟩
      intro z hz zw
      rcases le_or_gt z t with zt | tz
      · exact k z hz zt
      · exact vu z (h z (lt_trans hlt tz) (lt_of_le_of_lt zw wr) hz)
  rcases lt_or_ge b r with br | rb
  · obtain ⟨_, w, hw, all⟩ := Set.mem_setOf_iff.mp (extend b hb br)
    exact irrefl w (all w hw (Set.mem_Icc_iff.mp hw).2)
  · obtain ⟨w, sw, wr⟩ := mvtBetween hr
    have hw := Set.mem_Icc_iff.mpr
      ⟨le_trans as' (le_of_lt sw), le_trans (le_of_lt wr) rb⟩
    exact not_le_of_gt sw (top w (extend w hw wr))

-- A neighborhood of an interior point contains points on both sides.
private theorem mvtSides {x : R} (hx : x ∈ Set.Ioo a b) {P : R → Prop}
    (h : MVTNear x P) :
    ∃ u v, u ∈ Set.Icc a b ∧ v ∈ Set.Icc a b ∧ u < x ∧ x < v ∧ P u ∧ P v := by
  obtain ⟨ax, xb⟩ := Set.mem_Ioo_iff.mp hx
  have inside : MVTNear x (fun z => z ∈ Set.Icc a b) :=
    ⟨a, b, ax, xb, fun _ az zb => Set.mem_Icc_iff.mpr ⟨le_of_lt az, le_of_lt zb⟩⟩
  obtain ⟨l, r, hl, hr, k⟩ := mvtBoth inside h
  obtain ⟨u, lu, ux⟩ := mvtBetween hl
  obtain ⟨v, xv, vr⟩ := mvtBetween hr
  obtain ⟨hu, pu⟩ := k u lu (lt_trans ux hr)
  obtain ⟨hv, pv⟩ := k v (lt_trans hl xv) vr
  exact ⟨u, v, hu, hv, ux, xv, pu, pv⟩

-- If each interior point can be beaten, a point beating both
-- endpoints would let us improve everywhere on the closed interval.
private theorem mvtEndpoint (hab : a < b) (beats : R → R → Prop)
    (irrefl : ∀ x, ¬ beats x x)
    (merge : ∀ u v, (∀ z, beats z u → beats z v) ∨ (∀ z, beats z v → beats z u))
    (nearby : ∀ x ∈ Set.Icc a b, ∀ y, beats x y →
      MVTNear x (fun z => z ∈ Set.Icc a b → beats z y))
    (inside : ∀ x ∈ Set.Ioo a b, ∃ y ∈ Set.Icc a b, beats x y)
    (w : R) (hw : w ∈ Set.Icc a b) (aw : beats a w) (bw : beats b w) : False := by
  refine mvtNoImprovement hab beats irrefl merge ?_
  intro x hx
  have better : ∃ y ∈ Set.Icc a b, beats x y := by
    obtain ⟨ax, xb⟩ := Set.mem_Icc_iff.mp hx
    rcases lt_or_eq_of_le ax with hax | hax
    · rcases lt_or_eq_of_le xb with hxb | hxb
      · exact inside x (Set.mem_Ioo_iff.mpr ⟨hax, hxb⟩)
      · exact ⟨w, hw, hxb.symm ▸ bw⟩
    · exact ⟨w, hw, hax ▸ aw⟩
  obtain ⟨y, hy, xy⟩ := better
  exact ⟨y, hy, nearby x hx y xy⟩

end ClosedInterval

section Chords
variable {R : Type u} [OrderedField R]

-- Compare the two heights after the chord slope has been subtracted.
-- Keeping the factor (y - x) visible makes the change of sign explicit.
private theorem mvtChord {u v x y m : R} (h : y ≠ x) :
    ((u - v) / (y - x) * (y - x) < m * (y - x) ↔ u - m * y < v - m * x) ∧
    (m * (y - x) < (u - v) / (y - x) * (y - x) ↔ v - m * x < u - m * y) := by
  have nz : y - x ≠ 0 := fun hz => h ((sub_eq_zero _ _).mp hz)
  rw [div_mul_cancel₀ _ _ nz, mul_sub]
  refine ⟨mvtSwap _ _ _ _, ?_⟩
  rw [← neg_lt_neg_iff (u - v) (m * y - m * x), neg_sub, neg_sub]
  exact mvtSwap _ _ _ _

private theorem mvtEnds {a b : R} (hab : a < b) (u v : R) :
    u - (v - u) / (b - a) * a = v - (v - u) / (b - a) * b := by
  have h := mvtChord (u := v) (v := u) (m := (v - u) / (b - a)) (ne_of_gt hab)
  exact le_antisymm (le_of_not_gt fun k => lt_irrefl _ (h.1.mpr k))
    (le_of_not_gt fun k => lt_irrefl _ (h.2.mpr k))

end Chords

section NativeFunctions
variable {R : Type u} [SetModel R] [CompleteOrderedField R]
variable {a b : R}

/-- Relative continuity in the order topology. Endpoint neighborhoods
are tested only against points in [a,b]. -/
def leanMVTContinuousOn (f : R → R) (a b : R) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ l r, l < f x → f x < r →
    MVTNear x (fun y => y ∈ Set.Icc a b → l < f y ∧ f y < r)

/-- The limit of the secant slopes at x is d. The puncture excludes y = x. -/
def leanMVTHasDerivativeAt (f : R → R) (x d : R) : Prop :=
  ∀ l r, l < d → d < r →
    MVTNear x (fun y => y ≠ x →
      l < (f y - f x) / (y - x) ∧ (f y - f x) / (y - x) < r)

/-- Subtract the linear part of the chord. -/
def leanMVTTilt (f : R → R) (m : R) : R → R :=
  fun x => f x - m * x

private theorem leanMVTTilt_continuous (f : R → R) (m : R)
    (hf : leanMVTContinuousOn f a b) : leanMVTContinuousOn (leanMVTTilt f m) a b := by
  intro x hx l r hl hr
  change l < f x - m * x at hl
  change f x - m * x < r at hr
  obtain ⟨p, lp, px⟩ := mvtBetween (lt_sub_iff_add_lt.mp hl)
  obtain ⟨q, xq, qr⟩ := mvtBetween (sub_lt_iff_lt_add.mp hr)
  have lin := mvtLinear (sub_lt_iff_lt_add'.mpr qr) (lt_sub_iff_add_lt'.mpr lp)
  refine mvtMapNear (mvtBoth (hf x hx p q px xq) lin) ?_
  intro y h hy
  obtain ⟨py, yq⟩ := h.1 hy
  exact ⟨lt_sub_iff_add_lt.mpr (lt_trans (lt_sub_iff_add_lt'.mp h.2.2) py),
    sub_lt_iff_lt_add.mpr (lt_trans yq (sub_lt_iff_lt_add'.mp h.2.1))⟩

-- If the derivative differs from m, nearby heights lie strictly on
-- opposite sides of the height at x. The order reverses on the left.
private theorem leanMVTTilt_crosses (f : R → R) {x d m : R}
    (hx : x ∈ Set.Ioo a b) (hd : leanMVTHasDerivativeAt f x d) (hne : d ≠ m) :
    (∃ u ∈ Set.Icc a b, leanMVTTilt f m u < leanMVTTilt f m x) ∧
    (∃ v ∈ Set.Icc a b, leanMVTTilt f m x < leanMVTTilt f m v) := by
  rcases lt_or_gt_of_ne hne with dm | md
  · obtain ⟨u, v, hu, hv, ux, xv, pu, pv⟩ :=
      mvtSides hx (hd (d - 1) m (sub_lt_self _ zero_lt_one) dm)
    have left := mul_lt_mul_of_neg_right (pu (ne_of_lt ux)).2 (sub_neg.mpr ux)
    have right := mul_lt_mul_of_pos_right (pv (ne_of_gt xv)).2 (sub_pos.mpr xv)
    exact ⟨⟨v, hv, (mvtChord (ne_of_gt xv)).1.mp right⟩,
      ⟨u, hu, (mvtChord (ne_of_lt ux)).2.mp left⟩⟩
  · obtain ⟨u, v, hu, hv, ux, xv, pu, pv⟩ :=
      mvtSides hx (hd m (d + 1) md (lt_add_one _))
    have left := mul_lt_mul_of_neg_right (pu (ne_of_lt ux)).1 (sub_neg.mpr ux)
    have right := mul_lt_mul_of_pos_right (pv (ne_of_gt xv)).1 (sub_pos.mpr xv)
    exact ⟨⟨u, hu, (mvtChord (ne_of_lt ux)).1.mp left⟩,
      ⟨v, hv, (mvtChord (ne_of_gt xv)).2.mp right⟩⟩

/-- Lagrange's mean value theorem. The derivative need only exist on
the open interval. No continuity of the derivative is assumed. -/
theorem leanMVT_exists (f : R → R) (hab : a < b)
    (hf : leanMVTContinuousOn f a b)
    (hd : ∀ x ∈ Set.Ioo a b, ∃ d, leanMVTHasDerivativeAt f x d) :
    ∃ c ∈ Set.Ioo a b, leanMVTHasDerivativeAt f c ((f b - f a) / (b - a)) := by
  let m := (f b - f a) / (b - a)
  let g := leanMVTTilt f m
  have equal : g a = g b := mvtEnds hab (f a) (f b)
  have hg : leanMVTContinuousOn g a b := leanMVTTilt_continuous f m hf
  apply Classical.byContradiction
  intro missed
  have crosses (x : R) (hx : x ∈ Set.Ioo a b) :
      (∃ u ∈ Set.Icc a b, g u < g x) ∧ (∃ v ∈ Set.Icc a b, g x < g v) := by
    obtain ⟨d, h⟩ := hd x hx
    have ne : d ≠ m := by
      intro e
      subst d
      exact missed ⟨x, hx, h⟩
    exact leanMVTTilt_crosses f hx h ne
  -- Hence no interior point can be a maximum.
  have upper (w : R) (hw : w ∈ Set.Icc a b) : g w ≤ g a := by
    apply le_of_not_gt
    intro aw
    refine mvtEndpoint hab (fun x y => g x < g y) (fun x => lt_irrefl (g x))
      ?_ ?_ (fun x hx => (crosses x hx).2) w hw aw (equal ▸ aw)
    · intro u v
      rcases le_total (g u) (g v) with h | h
      · exact Or.inl fun _ hz => lt_of_lt_of_le hz h
      · exact Or.inr fun _ hz => lt_of_lt_of_le hz h
    · intro x hx y xy
      exact mvtMapNear (hg x hx (g x - 1) (g y) (sub_lt_self _ zero_lt_one) xy)
        (fun _ h hz => (h hz).2)
  -- Nor can an interior point be a minimum.
  have lower (w : R) (hw : w ∈ Set.Icc a b) : g a ≤ g w := by
    apply le_of_not_gt
    intro wa
    refine mvtEndpoint hab (fun x y => g y < g x) (fun x => lt_irrefl (g x))
      ?_ ?_ (fun x hx => (crosses x hx).1) w hw wa (equal ▸ wa)
    · intro u v
      rcases le_total (g u) (g v) with h | h
      · exact Or.inr fun _ hz => lt_of_le_of_lt h hz
      · exact Or.inl fun _ hz => lt_of_le_of_lt h hz
    · intro x hx y yx
      exact mvtMapNear (hg x hx (g y) (g x + 1) yx (lt_add_one _))
        (fun _ h hz => (h hz).1)
  -- Both bounds coincide. An interior point still has a higher neighbor.
  obtain ⟨x, ax, xb⟩ := mvtBetween hab
  obtain ⟨v, hv, xv⟩ := (crosses x (Set.mem_Ioo_iff.mpr ⟨ax, xb⟩)).2
  have hx := Set.mem_Icc_iff.mpr ⟨le_of_lt ax, le_of_lt xb⟩
  exact not_lt_of_ge (le_trans (upper v hv) (lower x hx)) xv

/-- The same assertion with a supplied derivative function. Values of
f' outside the open interval are irrelevant. -/
theorem leanMVT (f f' : R → R) (hab : a < b)
    (hf : leanMVTContinuousOn f a b)
    (hd : ∀ x ∈ Set.Ioo a b, leanMVTHasDerivativeAt f x (f' x)) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc, slope⟩ := leanMVT_exists f hab hf (fun x hx => ⟨f' x, hd x hx⟩)
  refine ⟨c, hc, ?_⟩
  -- A punctured interval limit has only one value.
  have unique {s t : R} (hs : leanMVTHasDerivativeAt f c s)
      (ht : leanMVTHasDerivativeAt f c t) : t ≤ s := by
    apply le_of_not_gt
    intro st
    obtain ⟨p, sp, pt⟩ := mvtBetween st
    have k := mvtBoth (hs (s - 1) p (sub_lt_self _ zero_lt_one) sp)
      (ht p (t + 1) pt (lt_add_one t))
    obtain ⟨u, _, _, _, uc, _, h, _⟩ := mvtSides hc k
    exact lt_irrefl p (lt_trans (h.2 (ne_of_lt uc)).1 (h.1 (ne_of_lt uc)).2)
  exact le_antisymm (unique slope (hd c hc)) (unique (hd c hc) slope)

end NativeFunctions

section BundledFunctions
variable {R : Type u} [SetModel R] [CompleteOrderedField R] [SetModel (R × R)]

local notation "Whole" => (Set.univ : Set R)
variable {a b : R}

/-- Relative continuity in the order topology. Endpoint neighborhoods
are tested only against points in [a,b]. -/
def aimMVTContinuousOn (f : Function Whole Whole) (a b : R) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ l r, l < f x → f x < r →
    MVTNear x (fun y => y ∈ Set.Icc a b → l < f y ∧ f y < r)

/-- The limit of the secant slopes at x is d. The puncture excludes y = x. -/
def aimMVTHasDerivativeAt (f : Function Whole Whole) (x d : R) : Prop :=
  ∀ l r, l < d → d < r →
    MVTNear x (fun y => y ≠ x →
      l < (f y - f x) / (y - x) ∧ (f y - f x) / (y - x) < r)

/-- Subtract the linear part of the chord. -/
def aimMVTTilt (f : Function Whole Whole) (m : R) : Function Whole Whole :=
  Function.ofLean (fun x => f x - m * x)

private theorem aimMVTTilt_continuous (f : Function Whole Whole) (m : R)
    (hf : aimMVTContinuousOn f a b) : aimMVTContinuousOn (aimMVTTilt f m) a b := by
  intro x hx l r hl hr
  change l < f x - m * x at hl
  change f x - m * x < r at hr
  obtain ⟨p, lp, px⟩ := mvtBetween (lt_sub_iff_add_lt.mp hl)
  obtain ⟨q, xq, qr⟩ := mvtBetween (sub_lt_iff_lt_add.mp hr)
  have lin := mvtLinear (sub_lt_iff_lt_add'.mpr qr) (lt_sub_iff_add_lt'.mpr lp)
  refine mvtMapNear (mvtBoth (hf x hx p q px xq) lin) ?_
  intro y h hy
  obtain ⟨py, yq⟩ := h.1 hy
  exact ⟨lt_sub_iff_add_lt.mpr (lt_trans (lt_sub_iff_add_lt'.mp h.2.2) py),
    sub_lt_iff_lt_add.mpr (lt_trans yq (sub_lt_iff_lt_add'.mp h.2.1))⟩

-- If the derivative differs from m, nearby heights lie strictly on
-- opposite sides of the height at x. The order reverses on the left.
private theorem aimMVTTilt_crosses (f : Function Whole Whole) {x d m : R}
    (hx : x ∈ Set.Ioo a b) (hd : aimMVTHasDerivativeAt f x d) (hne : d ≠ m) :
    (∃ u ∈ Set.Icc a b, aimMVTTilt f m u < aimMVTTilt f m x) ∧
    (∃ v ∈ Set.Icc a b, aimMVTTilt f m x < aimMVTTilt f m v) := by
  rcases lt_or_gt_of_ne hne with dm | md
  · obtain ⟨u, v, hu, hv, ux, xv, pu, pv⟩ :=
      mvtSides hx (hd (d - 1) m (sub_lt_self _ zero_lt_one) dm)
    have left := mul_lt_mul_of_neg_right (pu (ne_of_lt ux)).2 (sub_neg.mpr ux)
    have right := mul_lt_mul_of_pos_right (pv (ne_of_gt xv)).2 (sub_pos.mpr xv)
    exact ⟨⟨v, hv, (mvtChord (ne_of_gt xv)).1.mp right⟩,
      ⟨u, hu, (mvtChord (ne_of_lt ux)).2.mp left⟩⟩
  · obtain ⟨u, v, hu, hv, ux, xv, pu, pv⟩ :=
      mvtSides hx (hd m (d + 1) md (lt_add_one _))
    have left := mul_lt_mul_of_neg_right (pu (ne_of_lt ux)).1 (sub_neg.mpr ux)
    have right := mul_lt_mul_of_pos_right (pv (ne_of_gt xv)).1 (sub_pos.mpr xv)
    exact ⟨⟨u, hu, (mvtChord (ne_of_lt ux)).1.mp left⟩,
      ⟨v, hv, (mvtChord (ne_of_gt xv)).2.mp right⟩⟩

/-- Lagrange's mean value theorem. The derivative need only exist on
the open interval. No continuity of the derivative is assumed. -/
theorem aimMVT_exists (f : Function Whole Whole) (hab : a < b)
    (hf : aimMVTContinuousOn f a b)
    (hd : ∀ x ∈ Set.Ioo a b, ∃ d, aimMVTHasDerivativeAt f x d) :
    ∃ c ∈ Set.Ioo a b, aimMVTHasDerivativeAt f c ((f b - f a) / (b - a)) := by
  let m := (f b - f a) / (b - a)
  let g := aimMVTTilt f m
  have equal : g a = g b := mvtEnds hab (f a) (f b)
  have hg : aimMVTContinuousOn g a b := aimMVTTilt_continuous f m hf
  apply Classical.byContradiction
  intro missed
  have crosses (x : R) (hx : x ∈ Set.Ioo a b) :
      (∃ u ∈ Set.Icc a b, g u < g x) ∧ (∃ v ∈ Set.Icc a b, g x < g v) := by
    obtain ⟨d, h⟩ := hd x hx
    have ne : d ≠ m := by
      intro e
      subst d
      exact missed ⟨x, hx, h⟩
    exact aimMVTTilt_crosses f hx h ne
  -- Hence no interior point can be a maximum.
  have upper (w : R) (hw : w ∈ Set.Icc a b) : g w ≤ g a := by
    apply le_of_not_gt
    intro aw
    refine mvtEndpoint hab (fun x y => g x < g y) (fun x => lt_irrefl (g x))
      ?_ ?_ (fun x hx => (crosses x hx).2) w hw aw (equal ▸ aw)
    · intro u v
      rcases le_total (g u) (g v) with h | h
      · exact Or.inl fun _ hz => lt_of_lt_of_le hz h
      · exact Or.inr fun _ hz => lt_of_lt_of_le hz h
    · intro x hx y xy
      exact mvtMapNear (hg x hx (g x - 1) (g y) (sub_lt_self _ zero_lt_one) xy)
        (fun _ h hz => (h hz).2)
  -- Nor can an interior point be a minimum.
  have lower (w : R) (hw : w ∈ Set.Icc a b) : g a ≤ g w := by
    apply le_of_not_gt
    intro wa
    refine mvtEndpoint hab (fun x y => g y < g x) (fun x => lt_irrefl (g x))
      ?_ ?_ (fun x hx => (crosses x hx).1) w hw wa (equal ▸ wa)
    · intro u v
      rcases le_total (g u) (g v) with h | h
      · exact Or.inr fun _ hz => lt_of_le_of_lt h hz
      · exact Or.inl fun _ hz => lt_of_le_of_lt h hz
    · intro x hx y yx
      exact mvtMapNear (hg x hx (g y) (g x + 1) yx (lt_add_one _))
        (fun _ h hz => (h hz).1)
  -- Both bounds coincide. An interior point still has a higher neighbor.
  obtain ⟨x, ax, xb⟩ := mvtBetween hab
  obtain ⟨v, hv, xv⟩ := (crosses x (Set.mem_Ioo_iff.mpr ⟨ax, xb⟩)).2
  have hx := Set.mem_Icc_iff.mpr ⟨le_of_lt ax, le_of_lt xb⟩
  exact not_lt_of_ge (le_trans (upper v hv) (lower x hx)) xv

/-- The same assertion with a supplied derivative function. Values of
f' outside the open interval are irrelevant. -/
theorem aimMVT (f f' : Function Whole Whole) (hab : a < b)
    (hf : aimMVTContinuousOn f a b)
    (hd : ∀ x ∈ Set.Ioo a b, aimMVTHasDerivativeAt f x (f' x)) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc, slope⟩ := aimMVT_exists f hab hf (fun x hx => ⟨f' x, hd x hx⟩)
  refine ⟨c, hc, ?_⟩
  -- A punctured interval limit has only one value.
  have unique {s t : R} (hs : aimMVTHasDerivativeAt f c s)
      (ht : aimMVTHasDerivativeAt f c t) : t ≤ s := by
    apply le_of_not_gt
    intro st
    obtain ⟨p, sp, pt⟩ := mvtBetween st
    have k := mvtBoth (hs (s - 1) p (sub_lt_self _ zero_lt_one) sp)
      (ht p (t + 1) pt (lt_add_one t))
    obtain ⟨u, _, _, _, uc, _, h, _⟩ := mvtSides hc k
    exact lt_irrefl p (lt_trans (h.2 (ne_of_lt uc)).1 (h.1 (ne_of_lt uc)).2)
  exact le_antisymm (unique slope (hd c hc)) (unique (hd c hc) slope)


/-- The bundled derivative records the chord slope in its graph. -/
theorem aimMVT_graph (f f' : Function Whole Whole) (hab : a < b)
    (hf : aimMVTContinuousOn f a b)
    (hd : ∀ x ∈ Set.Ioo a b, aimMVTHasDerivativeAt f x (f' x)) :
    ∃ c ∈ Set.Ioo a b, (c, (f b - f a) / (b - a)) ∈ f'.graph := by
  obtain ⟨c, hc, eq⟩ := aimMVT f f' hab hf hd
  refine ⟨c, hc, ?_⟩
  rw [← eq]
  exact f'.agrees ⟨c, Set.mem_univ⟩

-- Comparison only. Neither proof calls the other. These checks reduce
-- the two hypotheses and the auxiliary functions to the very same terms.
variable (f : Function Whole Whole) (x d : R)

#guard_expr aimMVTContinuousOn f a b =~ leanMVTContinuousOn f.toLean a b
#guard_expr aimMVTHasDerivativeAt f x d =~ leanMVTHasDerivativeAt f.toLean x d
#guard_expr (aimMVTTilt f d).toLean =~ leanMVTTilt f.toLean d

variable (g : R → R)

#guard_expr aimMVTContinuousOn (Function.ofLean g) a b =~ leanMVTContinuousOn g a b
#guard_expr aimMVTHasDerivativeAt (Function.ofLean g) x d =~ leanMVTHasDerivativeAt g x d

end BundledFunctions

end Aim

#print axioms Aim.leanMVT_exists
#print axioms Aim.aimMVT_exists
#print axioms Aim.leanMVT
#print axioms Aim.aimMVT
#print axioms Aim.aimMVT_graph
