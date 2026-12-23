/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Angular Mode Elimination for Periodic Entire Functions

Let `Q : ℂ → ℂ` be entire, `T`-periodic, with `‖Q z‖ ≤ C exp (a |Im z|)`. If
`a < 2π (N + 1) / T`, then `Q` is a trigonometric polynomial with frequencies `|n| ≤ N`:
`Q z = ∑_{|n| ≤ N} c_n exp (2π i n z / T)` (`eq_trigPoly_of_periodic_of_growth`).

The proof moves the contour of the `n`-th Fourier coefficient to `Im z = ∓R` (Cauchy on a
rectangle, the vertical sides cancel by periodicity), which bounds it by `C T exp (-k R)` with
`k = 2π|n|/T - a > 0`, so it vanishes. The Fourier series of the restriction to `ℝ` is then
finite, hence converges to `Q` on `ℝ`, and the identity theorem extends the equality to `ℂ`.

For a cubically symmetric field the angular moment `θ ↦ Q(θ)` has period `T = π/2`, so the
frequencies are `4n`. This is the step "Eliminating the angular modes" in Z. Qiu, *Universal
rotational invariance of three-dimensional spin models* (arXiv:2612.26587), Section 3:

* `eq_const_of_quarterPeriodic_of_growth_lt_four`: growth rate `a < 4` forces `Q` constant
  (Qiu's odd orders, where `a = 2μ = 12/5`);
* `eq_band_of_quarterPeriodic_of_growth_lt_eight`: growth rate `a < 8` leaves only the
  frequencies `0, ±4` (Qiu's even orders, where `a = 4μ = 24/5`). Removing the fourth harmonic
  is Qiu's two-reflection-plane lemma, not proved here.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularModes

open Complex MeasureTheory Filter Topology Set intervalIntegral
open scoped Real

/-- The `n`-th Fourier integral of `Q` along the horizontal line `Im z = Y`. -/
noncomputable def lineCoeff (Q : ℂ → ℂ) (T : ℝ) (n : ℤ) (Y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, Q (x + Y * I) * exp (-(2 * π * I * n * (x + Y * I)) / T)

/-- The integrand `Q z · e^{-2π i n z / T}`. -/
noncomputable def twisted (Q : ℂ → ℂ) (T : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  Q z * exp (-(2 * π * I * n * z) / T)

lemma twisted_periodic {Q : ℂ → ℂ} {T : ℝ} (hT : 0 < T) (hper : ∀ z, Q (z + T) = Q z)
    (n : ℤ) (z : ℂ) : twisted Q T n (z + T) = twisted Q T n z := by
  unfold twisted
  rw [hper]
  congr 1
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have : -(2 * π * I * n * (z + T)) / T = -(2 * π * I * n * z) / T + (-n : ℤ) * (2 * π * I) := by
    field_simp; push_cast; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma differentiable_twisted {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (T : ℝ) (n : ℤ) :
    Differentiable ℂ (twisted Q T n) := by
  unfold twisted
  exact hQ.mul ((differentiable_id.const_mul _).neg.div_const _).cexp

/-- The line coefficients do not depend on the height `Y`. -/
lemma lineCoeff_eq_zero_height {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {T : ℝ} (hT : 0 < T)
    (hper : ∀ z, Q (z + T) = Q z) (n : ℤ) (Y : ℝ) :
    lineCoeff Q T n Y = lineCoeff Q T n 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (twisted Q T n) 0 (T + Y * I)
    (differentiable_twisted hQ T n).differentiableOn
  have hre : (T + Y * I : ℂ).re = T := by simp
  have him : (T + Y * I : ℂ).im = Y := by simp
  simp only [hre, him, zero_re, zero_im, ofReal_zero, zero_mul, add_zero, zero_add] at h
  have hvert : (∫ y : ℝ in (0 : ℝ)..Y, twisted Q T n (T + y * I)) =
      ∫ y : ℝ in (0 : ℝ)..Y, twisted Q T n (y * I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [add_comm]
    exact twisted_periodic hT hper n _
  rw [hvert, add_sub_cancel_right] at h
  have h' : (∫ x : ℝ in (0 : ℝ)..T, twisted Q T n x) =
      ∫ x : ℝ in (0 : ℝ)..T, twisted Q T n (x + Y * I) := sub_eq_zero.mp h
  unfold lineCoeff
  simp only [twisted] at h'
  simp only [ofReal_zero, zero_mul, add_zero]
  exact h'.symm

/-- `‖lineCoeff Q T n Y‖ ≤ T C exp (a |Y| + 2π n Y / T)`. -/
lemma norm_lineCoeff_le {Q : ℂ → ℂ} {T C a : ℝ} (hT : 0 < T)
    (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (a * |z.im|)) (n : ℤ) (Y : ℝ) :
    ‖lineCoeff Q T n Y‖ ≤ C * Real.exp (a * |Y| + 2 * π * n * Y / T) * T := by
  unfold lineCoeff
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun x : ℝ => Q (x + Y * I) * exp (-(2 * π * I * n * (x + Y * I)) / T))
    (C := C * Real.exp (a * |Y| + 2 * π * n * Y / T)) fun x _ => by
      rw [norm_mul, norm_exp]
      have hre : (-(2 * π * I * n * ((x : ℂ) + Y * I)) / T).re = 2 * π * n * Y / T := by
        have : -(2 * π * I * n * ((x : ℂ) + Y * I)) / T =
            ((2 * π * n * Y / T : ℝ) : ℂ) + ((-(2 * π * n * x / T) : ℝ) : ℂ) * I := by
          push_cast; ring_nf; rw [I_sq]; ring
        rw [this]; simp
      rw [hre, Real.exp_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have := hb (x + Y * I)
      simpa using this
  rwa [sub_zero, abs_of_pos hT] at h

/-- A nonnegative quantity bounded by `K exp (-k R)` for all `R ≥ 0`, `k > 0`, vanishes. -/
lemma eq_zero_of_le_exp_neg {c : ℂ} {K k : ℝ} (hk : 0 < k)
    (h : ∀ R : ℝ, 0 ≤ R → ‖c‖ ≤ K * Real.exp (-k * R)) : c = 0 := by
  have ht : Tendsto (fun R : ℝ => K * Real.exp (-k * R)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) : Tendsto (fun R : ℝ => -k * R)
        atTop atBot))
    simpa using this.const_mul K
  have : ‖c‖ ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [eventually_ge_atTop 0] with R hR using h R hR)
  exact norm_le_zero_iff.mp this

/-- **High line coefficients vanish.** If `a < 2π|n|/T` then `lineCoeff Q T n 0 = 0`. -/
lemma lineCoeff_eq_zero {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {T C a : ℝ} (hT : 0 < T)
    (hper : ∀ z, Q (z + T) = Q z) (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (a * |z.im|)) {n : ℤ}
    (hn : a < 2 * π * |(n : ℝ)| / T) : lineCoeff Q T n 0 = 0 := by
  rcases le_or_gt 0 n with h0 | h0
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast h0
    rw [abs_of_nonneg hn'] at hn
    refine eq_zero_of_le_exp_neg (K := C * T) (k := 2 * π * n / T - a) (by linarith) fun R hR => ?_
    rw [← lineCoeff_eq_zero_height hQ hT hper n (-R)]
    refine (norm_lineCoeff_le hT hb n (-R)).trans (le_of_eq ?_)
    rw [abs_neg, abs_of_nonneg hR]
    ring_nf
  · have hn' : (n : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hn'] at hn
    have hneg : 2 * π * -(n : ℝ) / T = -(2 * π * n / T) := by ring
    rw [hneg] at hn
    refine eq_zero_of_le_exp_neg (K := C * T) (k := -(2 * π * n / T) - a) (by linarith)
      fun R hR => ?_
    rw [← lineCoeff_eq_zero_height hQ hT hper n R]
    refine (norm_lineCoeff_le hT hb n R).trans (le_of_eq ?_)
    rw [abs_of_nonneg hR]
    ring_nf

/-- **Angular mode elimination.** An entire `T`-periodic function of exponential type `a` in
`Im z`, with `a < 2π(N+1)/T`, is a trigonometric polynomial of degree at most `N`. -/
theorem eq_trigPoly_of_periodic_of_growth {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {T C a : ℝ}
    (hT : 0 < T) (hper : ∀ z, Q (z + T) = Q z) (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (a * |z.im|))
    (N : ℕ) (ha : a < 2 * π * (N + 1) / T) :
    ∃ c : ℤ → ℂ, ∀ z, Q z = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * exp (2 * π * I * n * z / T) := by
  have : Fact (0 < T) := ⟨hT⟩
  set q : ℝ → ℂ := fun x => Q x
  have hq0 : q 0 = q (0 + T) := by simp only [q, zero_add]; rw [← hper]; simp
  have hqc : Continuous q := hQ.continuous.comp continuous_ofReal
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 q, AddCircle.liftIco_continuous hq0
    hqc.continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff F n = (1 / T : ℂ) * lineCoeff Q T n 0 := by
    intro n
    change fourierCoeff (AddCircle.liftIco T 0 q) n = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, lineCoeff, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [q, fourier_coe_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  set s := Finset.Icc (-(N : ℤ)) N
  have hvan : ∀ n ∉ s, fourierCoeff F n = 0 := by
    intro n hn
    have hz : (N : ℤ) + 1 ≤ |n| := by
      simp only [s, Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hn' : (N : ℝ) + 1 ≤ |(n : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr hz
      push_cast at this
      exact this
    have hlt : a < 2 * π * |(n : ℝ)| / T :=
      ha.trans_le (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hT.le)
    rw [hcoef, lineCoeff_eq_zero hQ hT hper hb hlt, mul_zero]
  have hzero : ∀ n ∉ s, fourierCoeff F n • (fourier n : C(AddCircle T, ℂ)) = 0 := by
    intro n hn
    rw [hvan n hn, zero_smul]
  have hsum : Summable (fourierCoeff F) := summable_of_ne_finset_zero (s := s) hvan
  refine ⟨fourierCoeff F, ?_⟩
  set P : ℂ → ℂ := fun z => ∑ n ∈ s, fourierCoeff F n * exp (2 * π * I * n * z / T)
  -- equality on `[0, T)`
  have hreal : ∀ x ∈ Ico (0 : ℝ) T, Q x = P x := by
    intro x hx
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle T)
    have h2 : HasSum (fun i => fourierCoeff F i • fourier i (x : AddCircle T))
        (∑ i ∈ s, fourierCoeff F i • fourier i (x : AddCircle T)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        have := congrArg (fun g : C(AddCircle T, ℂ) => g (x : AddCircle T)) (hzero i hi)
        simpa using this
    have hFx : F (x : AddCircle T) = Q x := by
      change AddCircle.liftIco T 0 q x = _
      rw [AddCircle.liftIco_coe_apply (by simpa using hx)]
    rw [← hFx, h1.unique h2]
    simp only [P, smul_eq_mul, fourier_coe_apply]
  -- identity theorem
  have hP : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun n _ => ?_
    exact (differentiable_const _).mul (((differentiable_id.const_mul _).div_const _).cexp)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((T / 2 : ℝ) : ℂ), Q z = P z := by
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (T / 2 : ℝ), Q (t : ℂ) = P (t : ℂ) := by
      have : Ico (0 : ℝ) T ∈ 𝓝 (T / 2) := Ico_mem_nhds (by linarith) (by linarith)
      exact eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset this fun x hx => hreal x hx)
    have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (T / 2 : ℝ)) (𝓝[≠] ((T / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun t ht h => ht (ofReal_injective h))
    exact hmap.frequently hev.frequently
  intro z
  exact (analyticOnNhd_univ_iff_differentiable.mpr hQ).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_univ_iff_differentiable.mpr hP) isPreconnected_univ (mem_univ _) hfreq
    (mem_univ z)

/-! ## The cubic period `π/2` -/

/-- **Odd orders.** A `π/2`-periodic entire function of exponential type `a < 4` in `Im z` is
constant. Qiu's odd-order angular bound has `a = 2μ = 12/5`. -/
theorem eq_const_of_quarterPeriodic_of_growth_lt_four {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hper : ∀ z, Q (z + (π / 2 : ℝ)) = Q z) {C a : ℝ}
    (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (a * |z.im|)) (ha : a < 4) :
    ∀ z, Q z = Q 0 := by
  have hT : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨c, hc⟩ := eq_trigPoly_of_periodic_of_growth hQ hT hper hb 0 (by
    rw [show (2 * π * ((0 : ℕ) + 1) / (π / 2) : ℝ) = 4 by field_simp; norm_num]; exact ha)
  intro z
  rw [hc z, hc 0]
  simp

/-- **Even orders.** A `π/2`-periodic entire function of exponential type `a < 8` in `Im z` has
only the angular frequencies `0, ±4`. Qiu's even-order angular bound has `a = 4μ = 24/5`. -/
theorem eq_band_of_quarterPeriodic_of_growth_lt_eight {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hper : ∀ z, Q (z + (π / 2 : ℝ)) = Q z) {C a : ℝ}
    (hb : ∀ z, ‖Q z‖ ≤ C * Real.exp (a * |z.im|)) (ha : a < 8) :
    ∃ c0 c4 cm4 : ℂ, ∀ z, Q z = c0 + c4 * exp (4 * I * z) + cm4 * exp (-4 * I * z) := by
  have hT : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨c, hc⟩ := eq_trigPoly_of_periodic_of_growth hQ hT hper hb 1 (by
    rw [show (2 * π * ((1 : ℕ) + 1) / (π / 2) : ℝ) = 8 by field_simp; norm_num]; exact ha)
  refine ⟨c 0, c 1, c (-1), fun z => ?_⟩
  rw [hc z]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : 2 * π * I * ((1 : ℤ) : ℂ) * z / ((π / 2 : ℝ) : ℂ) = 4 * I * z := by
    push_cast; field_simp; ring
  have e2 : 2 * π * I * ((-1 : ℤ) : ℂ) * z / ((π / 2 : ℝ) : ℂ) = -4 * I * z := by
    push_cast; field_simp; ring
  rw [e1, e2]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one]
  ring

end StatMech.Ising.Scaling.AngularModes
