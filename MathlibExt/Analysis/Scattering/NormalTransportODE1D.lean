/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The normal transport estimate for `v_N` (nonlinear rigidity W6b)

In the normal gauge, Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), the normal-gauge transfer
before `thm:normal-gauge-2-tensor-Fredholm-est`) reduce the normal component of the gauge
potential to the transport equation `u^s_NN + A_NN v_N = 0`, where `A_NN` has principal symbol
`ξ + iF` and acts along `∂_x`. Their estimate
`‖v_N‖_{0,r} + ‖x²D_x v_N‖_{0,r} ≤ C ‖A_NN v_N‖_{0,r}` is proved here in one dimension, in the true
variable `x > 0` (the tangential variables and the other components are parameters, Fubini later).

Notation: `T v = x² v'` (so `x²D_x v = -i T v`), the scattering weight `wt r x = x^{2r} / x²`
(`H^{0,r}_sc` in one dimension: measure `dx / x²`, weight `x^r`), `nrm r g = ∫ wt r |g|²`, and
`A v = -i (T v - F v) + b v` (`A_NN`; `b` is the lower-order coefficient).

## Main results

* `energy_identity`: for `v ∈ C¹` with `tsupport v ⊆ (0, c)`,
  `nrm r (T v - F v) = nrm r (T v) + F² nrm r v + F ∫ 2r x^{2r-1} |v|²` (exact; no boundary terms).
* `transport_estimate_sq`: if `0 < F`, `4|r| c ≤ F`, `|b x| ≤ β + B x` on `(0, c)` with
  `β + B c ≤ F / 4` (planner RULING 14), then `nrm r (T v) + (3/8) F² nrm r v ≤ 2 nrm r (A v)`.
* `transport_estimate`: `√(nrm r v) + √(nrm r (T v)) ≤ (3 / F + 2) √(nrm r (A v))`.

## Controls (must fail)

* `estimate_fails_F_zero`: at `F = 0` (`A = -i T`) no constant works: `v(x) = φ(x / a)` has
  `nrm (T v) / nrm v = O(a²)` (weight `r = 1`).
* `kernel_reaches_c`, `estimate_fails_without_vanishing_at_c`: `v = e^{-F/x}` (Mathlib's
  `expNegInvGlue (x / F)`, smooth, zero on `x ≤ 0`) has `T v - F v = 0`, so the estimate on `(0, c)`
  fails if `v` need not vanish near `x = c`. The kernel of `x²∂_x - F` is the conjugation weight.

## Scope

`v` is `C¹` with `tsupport v ⊆ (0, c)`. SUV's `v_N` need not vanish near `x = 0`; the density of
such `v` in the graph space (`x = 0` is at infinity in scattering terms) is owed (REVIEW_W6AB A1).
No mathematical novelty is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalTransportODE1D

open Real MeasureTheory Set Filter Topology

/-! ## 1. Definitions -/

/-- Admissible `v_N`: `C¹` with `tsupport v ⊆ (0, c)` (it vanishes near `x = c`). -/
structure Adm (c : ℝ) (v : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 v
  supp : tsupport v ⊆ Ioo 0 c

/-- `T v = x² ∂_x v`; `x² D_x v = -i T v`. -/
def T (v : ℝ → ℂ) (x : ℝ) : ℂ := ((x ^ 2 : ℝ) : ℂ) * deriv v x

/-- The `H^{0,r}_sc` weight `x^{2r} / x²` (`= x^{2r-2}` for `x > 0`). -/
def wt (r x : ℝ) : ℝ := x ^ (2 * r) / x ^ 2

/-- `‖g‖²_{0,r} = ∫ x^{2r-2} |g|²`. -/
def nrm (r : ℝ) (g : ℝ → ℂ) : ℝ := ∫ x, wt r x * ‖g x‖ ^ 2

/-- `A_NN v = x² D_x v + iF v + b v = -i (T v - F v) + b v`. -/
def opA (F : ℝ) (b : ℝ → ℂ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (T v x - (F : ℂ) * v x) + b x * v x

/-! ## 2. Support bookkeeping -/

lemma Adm.isCompact {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) : IsCompact (tsupport v) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport v)
    (Metric.isBounded_Icc 0 c |>.subset (h.supp.trans Ioo_subset_Icc_self))

lemma Adm.eq_zero {c : ℝ} {v : ℝ → ℂ} (_h : Adm c v) {x : ℝ} (hx : x ∉ tsupport v) :
    v x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

lemma Adm.deriv_eq_zero {c : ℝ} {v : ℝ → ℂ} (_h : Adm c v) {x : ℝ} (hx : x ∉ tsupport v) :
    deriv v x = 0 := by
  by_contra hne
  exact hx (support_deriv_subset (f := v) hne)

lemma Adm.eventually_zero {c : ℝ} {v : ℝ → ℂ} (_h : Adm c v) {x : ℝ} (hx : x ∉ tsupport v) :
    v =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma Adm.pos {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) {x : ℝ} (hx : x ∈ tsupport v) : 0 < x :=
  (h.supp hx).1

lemma Adm.lt {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) {x : ℝ} (hx : x ∈ tsupport v) : x < c :=
  (h.supp hx).2

lemma Adm.continuous_deriv {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) : Continuous (deriv v) :=
  h.smooth.continuous_deriv le_rfl

lemma Adm.hasDerivAt {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) (x : ℝ) :
    HasDerivAt v (deriv v x) x :=
  ((h.smooth.differentiable one_ne_zero) x).hasDerivAt

/-- A function that is continuous on `(0, ∞)` and vanishes off `tsupport v` is integrable. -/
lemma Adm.integrable {c : ℝ} {v : ℝ → ℂ} (h : Adm c v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Ioi 0)) (h0 : ∀ x, x ∉ tsupport v → φ x = 0) : Integrable φ := by
  have hcont : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport v
    · exact hφ.continuousAt (Ioi_mem_nhds (h.pos hx))
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
      exact (h0 y hy).symm
  refine hcont.integrable_of_hasCompactSupport ?_
  refine h.isCompact.of_isClosed_subset (isClosed_tsupport φ) (closure_minimal ?_
    (isClosed_tsupport v))
  intro x hx
  by_contra hn
  exact hx (h0 x hn)

lemma continuousOn_wt (r : ℝ) : ContinuousOn (wt r) (Ioi 0) := by
  intro x hx
  have hx0 : x ≠ 0 := (ne_of_gt hx)
  exact ((continuousAt_id.rpow_const (Or.inl hx0)).div (continuousAt_id.pow 2)
    (pow_ne_zero 2 hx0)).continuousWithinAt

/-! ## 3. The energy identity -/

/-- `‖a - F b‖² = ‖a‖² + F²‖b‖² - 2F ⟪b, a⟫_ℝ` in `ℂ`. -/
lemma norm_sq_sub_smul (a b : ℂ) (F : ℝ) :
    ‖a - (F : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + F ^ 2 * ‖b‖ ^ 2 - 2 * F * (b.re * a.re + b.im * a.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma real_inner_eq (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  simp [Complex.inner]; ring

/-- `g = x^{2r} |v|²` has derivative `2r x^{2r-1} |v|² + x^{2r} 2⟪v, v'⟫` everywhere. -/
lemma hasDerivAt_wtNorm {c r : ℝ} {v : ℝ → ℂ} (h : Adm c v) (x : ℝ) :
    HasDerivAt (fun y => y ^ (2 * r) * ‖v y‖ ^ 2)
      ((2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 +
        x ^ (2 * r) * (2 * inner ℝ (v x) (deriv v x))) x := by
  by_cases hx : x ∈ tsupport v
  · have h1 := hasDerivAt_rpow_const (p := 2 * r) (Or.inl (h.pos hx).ne')
    exact h1.mul (h.hasDerivAt x).norm_sq
  · rw [h.eq_zero hx, h.deriv_eq_zero hx]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      inner_zero_left, add_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_zero hx] with y hy
    simp [hy]

/-- **Energy identity for `x²∂_x - F`** (exact): for `v ∈ C¹`, `tsupport v ⊆ (0, c)`,
`‖T v - F v‖²_{0,r} = ‖T v‖²_{0,r} + F² ‖v‖²_{0,r} + F ∫ 2r x^{2r-1} |v|²`. -/
theorem energy_identity {c : ℝ} (r F : ℝ) {v : ℝ → ℂ} (h : Adm c v) :
    nrm r (fun x => T v x - (F : ℂ) * v x) =
      nrm r (T v) + F ^ 2 * nrm r v + F * ∫ x, (2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 := by
  set g' : ℝ → ℝ := fun x => (2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 +
    x ^ (2 * r) * (2 * inner ℝ (v x) (deriv v x)) with hg'
  have hv := h.smooth.continuous
  have hd := h.continuous_deriv
  have zero_off : ∀ x, x ∉ tsupport v → v x = 0 ∧ deriv v x = 0 :=
    fun x hx => ⟨h.eq_zero hx, h.deriv_eq_zero hx⟩
  have cr : ContinuousOn (fun x : ℝ => x ^ (2 * r - 1)) (Ioi 0) := fun x hx =>
    (continuousAt_id.rpow_const (Or.inl (ne_of_gt hx))).continuousWithinAt
  have cr2 : ContinuousOn (fun x : ℝ => x ^ (2 * r)) (Ioi 0) := fun x hx =>
    (continuousAt_id.rpow_const (Or.inl (ne_of_gt hx))).continuousWithinAt
  have hnv : Continuous fun x => ‖v x‖ ^ 2 := (continuous_norm.comp hv).pow 2
  have hTv : Continuous (T v) := by
    unfold T; exact (Complex.continuous_ofReal.comp (continuous_pow 2)).mul hd
  have hin : Continuous fun x => inner ℝ (v x) (deriv v x) := hv.inner hd
  have i_g' : Integrable g' := by
    have hc' : ContinuousOn g' (Ioi 0) := by
      simp only [hg']
      exact ((continuousOn_const.mul cr).mul hnv.continuousOn).add
        (cr2.mul (continuousOn_const.mul hin.continuousOn))
    refine h.integrable hc' fun x hx => ?_
    obtain ⟨h1, h2⟩ := zero_off x hx; simp [hg', h1, h2]
  have i_g : Integrable fun x : ℝ => x ^ (2 * r) * ‖v x‖ ^ 2 :=
    h.integrable (cr2.mul hnv.continuousOn) fun x hx => by simp [(zero_off x hx).1]
  have hzero : ∫ x, g' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun x => hasDerivAt_wtNorm h x) i_g' i_g
  have cw := continuousOn_wt r
  have i1 : Integrable fun x => wt r x * ‖T v x‖ ^ 2 :=
    h.integrable (cw.mul ((continuous_norm.comp hTv).pow 2).continuousOn) fun x hx => by
      simp [T, (zero_off x hx).2]
  have i2 : Integrable fun x => wt r x * ‖v x‖ ^ 2 :=
    h.integrable (cw.mul hnv.continuousOn) fun x hx => by simp [(zero_off x hx).1]
  have i3 : Integrable fun x => (2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 :=
    h.integrable ((continuousOn_const.mul cr).mul hnv.continuousOn) fun x hx => by
      simp [(zero_off x hx).1]
  -- pointwise identity
  have hpt : ∀ x, wt r x * ‖T v x - (F : ℂ) * v x‖ ^ 2 =
      wt r x * ‖T v x‖ ^ 2 + F ^ 2 * (wt r x * ‖v x‖ ^ 2) +
        F * ((2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2) - F * g' x := by
    intro x
    by_cases hx : x ∈ tsupport v
    · have hx0 : 0 < x := h.pos hx
      rw [norm_sq_sub_smul, hg']
      simp only
      rw [real_inner_eq]
      have hw : wt r x * x ^ 2 = x ^ (2 * r) := by
        unfold wt; field_simp
      have hTre : (T v x).re = x ^ 2 * (deriv v x).re := by rw [T, Complex.re_ofReal_mul]
      have hTim : (T v x).im = x ^ 2 * (deriv v x).im := by rw [T, Complex.im_ofReal_mul]
      rw [hTre, hTim, ← hw]
      ring
    · obtain ⟨h1, h2⟩ := zero_off x hx
      simp [hg', T, h1, h2]
  unfold nrm
  simp_rw [hpt]
  rw [integral_sub ?a1 ?a2, integral_add ?a3 ?a4, integral_add ?a5 ?a6,
    integral_const_mul, integral_const_mul, integral_const_mul, hzero]
  · ring
  all_goals first
    | exact (i1.add (i2.const_mul _)).add (i3.const_mul _)
    | exact i_g'.const_mul _
    | exact i1.add (i2.const_mul _)
    | exact i3.const_mul _
    | exact i1
    | exact i2.const_mul _

/-! ## 4. The estimate -/

/-- The `r`-term is small on `(0, c)`: `F ∫ 2r x^{2r-1}|v|² ≥ -2F|r|c ‖v‖²_{0,r}`. -/
lemma r_term_ge {c r F : ℝ} (hF : 0 ≤ F) {v : ℝ → ℂ} (h : Adm c v) :
    -(2 * F * |r| * c) * nrm r v ≤ F * ∫ x, (2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 := by
  have hv := h.smooth.continuous
  have hnv : Continuous fun x => ‖v x‖ ^ 2 := (continuous_norm.comp hv).pow 2
  have cr : ContinuousOn (fun x : ℝ => x ^ (2 * r - 1)) (Ioi 0) := fun x hx =>
    (continuousAt_id.rpow_const (Or.inl (ne_of_gt hx))).continuousWithinAt
  have i2 : Integrable fun x => wt r x * ‖v x‖ ^ 2 :=
    h.integrable ((continuousOn_wt r).mul hnv.continuousOn) fun x hx => by
      simp [h.eq_zero hx]
  have i3 : Integrable fun x => (2 * r) * x ^ (2 * r - 1) * ‖v x‖ ^ 2 :=
    h.integrable ((continuousOn_const.mul cr).mul hnv.continuousOn) fun x hx => by
      simp [h.eq_zero hx]
  unfold nrm
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (i2.const_mul _) (i3.const_mul _) fun x => ?_
  by_cases hx : x ∈ tsupport v
  · have hx0 : 0 < x := h.pos hx
    have hxc : x < c := h.lt hx
    have hpow : x ^ (2 * r - 1) = x * wt r x := by
      unfold wt
      rw [Real.rpow_sub hx0, Real.rpow_one]
      field_simp
    have hwt : 0 ≤ wt r x := by unfold wt; positivity
    rw [hpow]
    have hn : 0 ≤ ‖v x‖ ^ 2 := sq_nonneg _
    have hab : -(|r| * c) * (wt r x * ‖v x‖ ^ 2) ≤ r * (x * wt r x) * ‖v x‖ ^ 2 := by
      have e1 : -(|r| * c) ≤ r * x := by
        have := neg_abs_le r
        nlinarith [abs_nonneg r, mul_le_mul_of_nonneg_left hxc.le (abs_nonneg r)]
      nlinarith [mul_le_mul_of_nonneg_right e1 (mul_nonneg hwt hn)]
    nlinarith [mul_le_mul_of_nonneg_left hab hF]
  · simp [h.eq_zero hx]

/-- **W6b, squared form.** `0 < F`, `4|r|c ≤ F`, `|b| ≤ β + Bx` on `(0, c)` with `β + Bc ≤ F/4`:
`‖T v‖²_{0,r} + (3/8) F² ‖v‖²_{0,r} ≤ 2 ‖A_NN v‖²_{0,r}`. -/
theorem transport_estimate_sq {c r F β B : ℝ} (hF : 0 < F)
    (hr : 4 * |r| * c ≤ F) (hB : 0 ≤ B) (hβB : β + B * c ≤ F / 4)
    {b : ℝ → ℂ} (hbc : ContinuousOn b (Ioi 0)) (hb : ∀ x ∈ Ioo 0 c, ‖b x‖ ≤ β + B * x)
    {v : ℝ → ℂ} (h : Adm c v) :
    nrm r (T v) + 3 / 8 * F ^ 2 * nrm r v ≤ 2 * nrm r (opA F b v) := by
  have hid := energy_identity r F h
  have hrt := r_term_ge (r := r) hF.le h
  have hv := h.smooth.continuous
  have hd := h.continuous_deriv
  have hnv : Continuous fun x => ‖v x‖ ^ 2 := (continuous_norm.comp hv).pow 2
  have hTv : Continuous (T v) := by
    unfold T; exact (Complex.continuous_ofReal.comp (continuous_pow 2)).mul hd
  have cw := continuousOn_wt r
  have zero_off : ∀ x, x ∉ tsupport v → v x = 0 ∧ deriv v x = 0 :=
    fun x hx => ⟨h.eq_zero hx, h.deriv_eq_zero hx⟩
  have cA : ContinuousOn (opA F b v) (Ioi 0) := by
    unfold opA
    exact (continuousOn_const.mul ((hTv.sub (continuous_const.mul hv)).continuousOn)).add
      (hbc.mul hv.continuousOn)
  have iA : Integrable fun x => wt r x * ‖opA F b v x‖ ^ 2 :=
    h.integrable (cw.mul ((continuous_norm.continuousOn.comp cA (mapsTo_univ _ _)).pow 2))
      fun x hx => by obtain ⟨h1, h2⟩ := zero_off x hx; simp [opA, T, h1, h2]
  have iS : Integrable fun x => wt r x * ‖T v x - (F : ℂ) * v x‖ ^ 2 :=
    h.integrable (cw.mul ((continuous_norm.comp (hTv.sub (continuous_const.mul hv))).pow 2
      |>.continuousOn)) fun x hx => by obtain ⟨h1, h2⟩ := zero_off x hx; simp [T, h1, h2]
  have i2 : Integrable fun x => wt r x * ‖v x‖ ^ 2 :=
    h.integrable (cw.mul hnv.continuousOn) fun x hx => by simp [(zero_off x hx).1]
  -- pointwise: |T v - F v|² ≤ 2|A v|² + (F²/8)|v|²
  have hS : nrm r (fun x => T v x - (F : ℂ) * v x) ≤
      2 * nrm r (opA F b v) + F ^ 2 / 8 * nrm r v := by
    unfold nrm
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iA.const_mul _)
      (i2.const_mul _)]
    refine integral_mono iS ((iA.const_mul _).add (i2.const_mul _)) fun x => ?_
    by_cases hx : x ∈ tsupport v
    · have hx0 : 0 < x := h.pos hx
      have hxc : x < c := h.lt hx
      have hwt : 0 ≤ wt r x := by unfold wt; positivity
      have hbx : ‖b x‖ ≤ F / 4 := by
        have := hb x ⟨hx0, hxc⟩
        nlinarith [mul_le_mul_of_nonneg_left hxc.le hB]
      have key : T v x - (F : ℂ) * v x = Complex.I * (opA F b v x - b x * v x) := by
        simp only [opA]; ring_nf; rw [Complex.I_sq]; ring
      have hp : ‖T v x - (F : ℂ) * v x‖ ^ 2 ≤ 2 * ‖opA F b v x‖ ^ 2 + 2 * ‖b x * v x‖ ^ 2 := by
        rw [key, norm_mul, Complex.norm_I, one_mul]
        have := norm_sub_le (opA F b v x) (b x * v x)
        nlinarith [sq_nonneg (‖opA F b v x‖ - ‖b x * v x‖), norm_nonneg (opA F b v x - b x * v x)]
      have hbv : ‖b x * v x‖ ^ 2 ≤ F ^ 2 / 16 * ‖v x‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have : ‖b x‖ ^ 2 ≤ (F / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbx 2
        nlinarith [sq_nonneg ‖v x‖]
      nlinarith [mul_le_mul_of_nonneg_left hp hwt, mul_le_mul_of_nonneg_left hbv hwt]
    · obtain ⟨h1, h2⟩ := zero_off x hx; simp [opA, T, h1, h2]
  have hcr : 2 * F * |r| * c ≤ F ^ 2 / 2 := by nlinarith
  have hn0 : 0 ≤ nrm r v := integral_nonneg fun x => by
    by_cases hx : x ∈ tsupport v
    · have : 0 < x := h.pos hx; unfold wt; positivity
    · simp [(zero_off x hx).1]
  nlinarith [mul_le_mul_of_nonneg_right hcr hn0]

lemma nrm_nonneg (r : ℝ) {g : ℝ → ℂ} (hz : ∀ x, x ≤ 0 → g x = 0) : 0 ≤ nrm r g :=
  integral_nonneg fun x => by
    by_cases hx : 0 < x
    · unfold wt; positivity
    · simp [hz x (not_lt.1 hx)]

/-- **W6b** (SUV's `‖v_N‖_{0,r} + ‖x²D_x v_N‖_{0,r} ≤ C ‖A_NN v_N‖_{0,r}`), `C = 3/F + 2`. -/
theorem transport_estimate {c r F β B : ℝ} (hF : 0 < F)
    (hr : 4 * |r| * c ≤ F) (hB : 0 ≤ B) (hβB : β + B * c ≤ F / 4)
    {b : ℝ → ℂ} (hbc : ContinuousOn b (Ioi 0)) (hb : ∀ x ∈ Ioo 0 c, ‖b x‖ ≤ β + B * x)
    {v : ℝ → ℂ} (h : Adm c v) :
    √(nrm r v) + √(nrm r (T v)) ≤ (3 / F + 2) * √(nrm r (opA F b v)) := by
  have hsq := transport_estimate_sq hF hr hB hβB hbc hb h
  have zv : ∀ x, x ≤ 0 → v x = 0 := fun x hx => h.eq_zero fun hs => (not_lt.2 hx) (h.pos hs)
  have zd : ∀ x, x ≤ 0 → deriv v x = 0 :=
    fun x hx => h.deriv_eq_zero fun hs => (not_lt.2 hx) (h.pos hs)
  have h0 := nrm_nonneg r zv
  have h1 := nrm_nonneg r (g := T v) fun x hx => by simp [T, zd x hx]
  set A := nrm r (opA F b v)
  have hA : 0 ≤ A := by nlinarith
  have ev : nrm r v ≤ (16 / (3 * F ^ 2)) * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have eT : nrm r (T v) ≤ 2 * A := by nlinarith
  have sA := Real.sqrt_nonneg A
  have s1 : √(nrm r v) ≤ 3 / F * √A := by
    rw [show 3 / F * √A = √((3 / F) ^ 2 * A) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt (ev.trans ?_)
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg F]
  have s2 : √(nrm r (T v)) ≤ 2 * √A := by
    rw [show 2 * √A = √(2 ^ 2 * A) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

/-! ## 5. Controls -/

/-- The bump `φ(s) = e^{-1/(s-1)} e^{-1/(2-s)}` on `(1, 2)`. -/
def bump (s : ℝ) : ℝ := expNegInvGlue (s - 1) * expNegInvGlue (2 - s)

lemma contDiff_bump : ContDiff ℝ 1 bump :=
  ((expNegInvGlue.contDiff).comp (contDiff_id.sub contDiff_const)).mul
    ((expNegInvGlue.contDiff).comp (contDiff_const.sub contDiff_id))

lemma bump_eq_zero {s : ℝ} (hs : s ∉ Ioo 1 2) : bump s = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with hs | hs
  · simp [bump, expNegInvGlue.zero_of_nonpos (by linarith : s - 1 ≤ 0)]
  · simp [bump, expNegInvGlue.zero_of_nonpos (by linarith : 2 - s ≤ 0)]

lemma bump_pos {s : ℝ} (hs : s ∈ Ioo 1 2) : 0 < bump s :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith [hs.1]))
    (expNegInvGlue.pos_of_pos (by linarith [hs.2]))

lemma wt_one {x : ℝ} (hx : x ≠ 0) : wt 1 x = 1 := by
  rw [wt, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact div_self (pow_ne_zero 2 hx)

/-- At `r = 1` the weight is `1` on every function vanishing at `0`. -/
lemma nrm_one {g : ℝ → ℂ} (h0 : g 0 = 0) : nrm 1 g = ∫ x, ‖g x‖ ^ 2 := by
  unfold nrm
  congr 1; ext x
  by_cases hx : x = 0
  · simp [hx, h0]
  · rw [wt_one hx, one_mul]

lemma continuous_bump : Continuous bump := contDiff_bump.continuous

lemma continuous_deriv_bump : Continuous (deriv bump) := contDiff_bump.continuous_deriv le_rfl

lemma integrable_of_supp_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ s, s ∉ Ioo (1 : ℝ) 2 → f s = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc fun s hs =>
    h0 s fun h => hs (Ioo_subset_Icc_self h))

lemma bump_int_pos : 0 < ∫ s, bump s ^ 2 := by
  have hi : Integrable fun s => bump s ^ 2 :=
    integrable_of_supp_Icc (continuous_bump.pow 2) fun s hs => by simp [bump_eq_zero hs]
  rw [integral_pos_iff_support_of_nonneg (fun s => sq_nonneg _) hi]
  have : Ioo (1 : ℝ) 2 ⊆ Function.support fun s => bump s ^ 2 := fun s hs =>
    (pow_pos (bump_pos hs) 2).ne'
  refine lt_of_lt_of_le ?_ (measure_mono this)
  simp

/-- The scaled bump `v_a(x) = φ(x / a)`. -/
def vScale (a : ℝ) (x : ℝ) : ℂ := (bump (x / a) : ℂ)

lemma hasDerivAt_vScale {a : ℝ} (x : ℝ) :
    HasDerivAt (vScale a) ((deriv bump (x / a) / a : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / a) (1 / a) x := (hasDerivAt_id x).div_const a
  have h2 : HasDerivAt bump (deriv bump (x / a)) (x / a) :=
    ((contDiff_bump.differentiable one_ne_zero) _).hasDerivAt
  have := (h2.comp x h1).ofReal_comp
  convert this using 1
  · funext y; simp [vScale]
  · push_cast; ring

lemma vScale_adm {a c : ℝ} (ha : 0 < a) (hac : 2 * a < c) : Adm c (vScale a) := by
  refine ⟨?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_bump.comp (contDiff_id.div_const a))
  · have hs : Function.support (vScale a) ⊆ Icc a (2 * a) := by
      intro x hx
      by_contra hn
      have : x / a ∉ Ioo 1 2 := fun ⟨h1, h2⟩ => hn ⟨by
        rw [lt_div_iff₀ ha] at h1; linarith, by rw [div_lt_iff₀ ha] at h2; linarith⟩
      exact hx (by simp [vScale, bump_eq_zero this])
    exact (closure_minimal hs isClosed_Icc).trans fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma nrm_vScale {a : ℝ} (ha : 0 < a) : nrm 1 (vScale a) = a * ∫ s, bump s ^ 2 := by
  rw [nrm_one (by simp [vScale, bump_eq_zero (show (0 : ℝ) ∉ Ioo 1 2 by norm_num)])]
  have := MeasureTheory.Measure.integral_comp_div (fun s => bump s ^ 2) a
  simp only [smul_eq_mul, abs_of_pos ha] at this
  rw [← this]
  congr 1; ext x
  simp [vScale, Complex.norm_real]

lemma nrm_T_vScale {a : ℝ} (ha : 0 < a) :
    nrm 1 (T (vScale a)) = a ^ 3 * ∫ s, s ^ 4 * deriv bump s ^ 2 := by
  rw [nrm_one (by simp [T])]
  have := MeasureTheory.Measure.integral_comp_div (fun s => s ^ 4 * deriv bump s ^ 2) a
  simp only [smul_eq_mul, abs_of_pos ha] at this
  have e : ∀ x, ‖T (vScale a) x‖ ^ 2 = a ^ 2 * ((x / a) ^ 4 * deriv bump (x / a) ^ 2) := by
    intro x
    rw [T, (hasDerivAt_vScale x).deriv, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, this]
  ring

/-- **Control (F0).** At `F = 0`, `β = B = 0`, `A_NN = -i T`, and no `C` gives
`‖v‖²_{0,1} ≤ C ‖A v‖²_{0,1}` (weight `r = 1`): the hypothesis `0 < F` cannot be dropped. -/
theorem estimate_fails_F_zero {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, ∀ v : ℝ → ℂ, Adm c v → nrm 1 v ≤ C * nrm 1 (opA 0 0 v) := by
  rintro ⟨C, hC⟩
  set K0 := ∫ s, bump s ^ 2
  set K1 := ∫ s, s ^ 4 * deriv bump s ^ 2
  have hK0 : 0 < K0 := bump_int_pos
  have hK1 : 0 ≤ K1 := integral_nonneg fun s => by positivity
  set a := min (c / 4) (√(K0 / (2 * (|C| * K1 + 1)))) with ha_def
  have hden : 0 < 2 * (|C| * K1 + 1) := by positivity
  have ha : 0 < a := lt_min (by linarith) (Real.sqrt_pos.2 (div_pos hK0 hden))
  have hac : 2 * a < c := by linarith [min_le_left (c / 4) (√(K0 / (2 * (|C| * K1 + 1))))]
  have ha2 : a ^ 2 ≤ K0 / (2 * (|C| * K1 + 1)) := by
    have h1 : a ≤ √(K0 / (2 * (|C| * K1 + 1))) := min_le_right _ _
    calc a ^ 2 ≤ √(K0 / (2 * (|C| * K1 + 1))) ^ 2 := pow_le_pow_left₀ ha.le h1 2
      _ = _ := Real.sq_sqrt (div_pos hK0 hden).le
  have key := hC (vScale a) (vScale_adm ha hac)
  have hopA : nrm 1 (opA 0 0 (vScale a)) = nrm 1 (T (vScale a)) := by
    unfold nrm opA; congr 1; ext x
    simp [Complex.norm_I]
  rw [hopA, nrm_vScale ha, nrm_T_vScale ha] at key
  -- a K0 ≤ C a³ K1 ≤ |C| K1 a³, and |C| K1 a² ≤ K0 / 2
  have h3 : C * (a ^ 3 * K1) ≤ |C| * K1 * a ^ 2 * a := by
    have := le_abs_self C
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ a ^ 3 * K1)]
  have h4 : |C| * K1 * a ^ 2 ≤ K0 / 2 := by
    rw [le_div_iff₀ hden] at ha2
    nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hK1]
  nlinarith [mul_le_mul_of_nonneg_right h4 ha.le]

/-- The kernel function `e^{-F/x}` (zero for `x ≤ 0`). -/
def kerFun (F : ℝ) (x : ℝ) : ℂ := (expNegInvGlue (x / F) : ℂ)

lemma kerFun_eq_zero {F x : ℝ} (hF : 0 < F) (hx : x ≤ 0) : kerFun F x = 0 := by
  simp [kerFun, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hF.le)]

lemma contDiff_kerFun (F : ℝ) : ContDiff ℝ 1 (kerFun F) :=
  Complex.ofRealCLM.contDiff.comp ((expNegInvGlue.contDiff).comp (contDiff_id.div_const F))

/-- **`e^{-F/x}` solves `x²∂_x v = F v`** everywhere on `ℝ`. -/
theorem kernel_reaches_c {F : ℝ} (hF : 0 < F) (x : ℝ) :
    T (kerFun F) x - (F : ℂ) * kerFun F x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hz : kerFun F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using kerFun_eq_zero hF (le_of_lt hy)
    simp [T, hz.deriv_eq, kerFun_eq_zero hF hx.le]
  · simp [T, kerFun_eq_zero hF le_rfl]
  · have he : kerFun F =ᶠ[𝓝 x] fun y => ((Real.exp (-F * y⁻¹) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy0 : 0 < y / F := div_pos hy hF
      simp only [kerFun, expNegInvGlue, not_le.2 hy0, ite_false, inv_div]
      congr 2; field_simp
    have hd : HasDerivAt (fun y => ((Real.exp (-F * y⁻¹) : ℝ) : ℂ))
        ((Real.exp (-F * x⁻¹) * (-F * -(x ^ 2)⁻¹) : ℝ) : ℂ) x :=
      (((hasDerivAt_inv hx.ne').const_mul (-F)).exp).ofReal_comp
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [T, he.deriv_eq, hd.deriv, he.eq_of_nhds]
    push_cast
    field_simp
    ring

/-- **Control (C0).** If `v` need not vanish near `x = c`, the estimate on `(0, c)` fails:
`v = e^{-F/x}` (smooth, zero on `x ≤ 0`) has `T v - F v = 0` and `∫_{(0,c)} |v|² > 0`. -/
theorem estimate_fails_without_vanishing_at_c {c F : ℝ} (hc : 0 < c) (hF : 0 < F) :
    ¬ ∃ C : ℝ, ∀ v : ℝ → ℂ, ContDiff ℝ 1 v → (∀ x, x ≤ 0 → v x = 0) →
      ∫ x in Ioo 0 c, wt 1 x * ‖v x‖ ^ 2 ≤
        C * ∫ x in Ioo 0 c, wt 1 x * ‖T v x - (F : ℂ) * v x‖ ^ 2 := by
  rintro ⟨C, hC⟩
  have key := hC (kerFun F) (contDiff_kerFun F) fun x hx => kerFun_eq_zero hF hx
  simp_rw [kernel_reaches_c hF, norm_zero] at key
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    integral_zero] at key
  have e : ∀ x, wt 1 x * ‖kerFun F x‖ ^ 2 = ‖kerFun F x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx, kerFun_eq_zero hF le_rfl]
    · rw [wt_one hx, one_mul]
  simp_rw [e] at key
  have hcont : Continuous fun x => ‖kerFun F x‖ ^ 2 :=
    (continuous_norm.comp (contDiff_kerFun F).continuous).pow 2
  have hi : IntegrableOn (fun x => ‖kerFun F x‖ ^ 2) (Ioo 0 c) :=
    (hcont.integrableOn_Icc (a := 0) (b := c)).mono_set Ioo_subset_Icc_self
  have hpos : 0 < ∫ x in Ioo 0 c, ‖kerFun F x‖ ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => sq_nonneg _) hi]
    have : Ioo 0 c ⊆ (Function.support fun x => ‖kerFun F x‖ ^ 2) ∩ Ioo 0 c := by
      intro x hx
      refine ⟨?_, hx⟩
      have : 0 < expNegInvGlue (x / F) := expNegInvGlue.pos_of_pos (div_pos hx.1 hF)
      simp [kerFun, this.ne']
    refine lt_of_lt_of_le ?_ (measure_mono this)
    simp [hc]
  linarith

end MathlibExt.Analysis.Scattering.NormalTransportODE1D
