/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaMid3D

/-!
# Per-box decomposition for d4 (rung A2-3d-4e of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

Case (I) for any low cut-off `(a, b) ≤ (μ/8, l/8)`, and the per-box decomposition
`f = S_{μ/8} f + Σ_κ P_κ f` (telescoping, then a limit on the Fourier side: dominated convergence
and Fatou), with weighted Cauchy–Schwarz over the pieces.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open scoped ENNReal ContDiff SchwartzMap

theorem lintegral_box_lowmul_le' {μ l a b : ℝ} (hμ : 0 < μ) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (haμ : a ≤ μ / 8) (hbl : b ≤ l / 8) {f h : R3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (scaleK a b kB kB) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (((∫ y, ‖scaleK a b kB kB y‖) * M) ^ 2) *
        ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
  set L := scaleK a b kB kB
  set W := scaleK (2 * μ) (2 * l) kB kB
  have hL : Integrable L := integrable_scaleK' ha hb integrable_kB
    integrable_kB
  have hW : Integrable W := integrable_scaleK' (by positivity) (by positivity) integrable_kB
    integrable_kB
  have hLm : Measurable L := measurable_scaleK measurable_kB measurable_kB
  have hWm : Measurable W := measurable_scaleK measurable_kB measurable_kB
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  set u := planeConv L f
  have hu : Continuous u := continuous_planeConv hL hf.continuous hM
  have hu1 : Integrable u := integrable_planeConv hL hLm hf1 hf.continuous.measurable
  have huM : ∀ x, ‖u x‖ ≤ (∫ y, ‖L y‖) * M := norm_planeConv_le hL hM
  have hFu : ∀ ζ, 𝓕 u ζ = ((phiB (inner ℝ (ev 0) ζ / a) *
      phiB (inner ℝ (ev 1) ζ / b) : ℝ) : ℂ) * 𝓕 f ζ :=
    fourier_planeConv_kB ha hb hf1 hf.continuous.measurable
  have hFu1 : Integrable (𝓕 u) := by
    have e : 𝓕 u = fun ζ => ((phiB (inner ℝ (ev 0) ζ / a) *
        phiB (inner ℝ (ev 1) ζ / b) : ℝ) : ℂ) * 𝓕 f ζ := funext hFu
    rw [e]
    refine (integrable_fourier_cc hf hfc).bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall
      fun ζ => ?_)
    · exact (Complex.continuous_ofReal.comp ((contDiff_phiB.continuous.comp (by fun_prop)).mul
        (contDiff_phiB.continuous.comp (by fun_prop)))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phiB_nonneg _)
        (phiB_nonneg _))]
      simpa using mul_le_mul (phiB_le_one _) (phiB_le_one _) (phiB_nonneg _) zero_le_one
  set hn := planeConv W h
  have hn1 : Integrable hn := integrable_planeConv hW hWm hh1 hh.continuous.measurable
  have hFn : ∀ η, 𝓕 hn η = ((phiB (inner ℝ (ev 0) η / (2 * μ)) *
      phiB (inner ℝ (ev 1) η / (2 * l)) : ℝ) : ℂ) * 𝓕 h η :=
    fourier_planeConv_kB (by positivity) (by positivity) hh1 hh.continuous.measurable
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have hnM : ∀ x, ‖hn x‖ ≤ (∫ y, ‖W y‖) * Mh := norm_planeConv_le hW hMh
  -- Step A: on the box only `hn` matters.
  have hA : ∀ ξ ∈ boxS μ l, 𝓕 (fun x => u x * h x) ξ = 𝓕 (fun x => u x * hn x) ξ := by
    intro ξ hξ
    rw [fourier_mul_eq_integral hu hu1 hFu1 hh1, fourier_mul_eq_integral hu hu1 hFu1 hn1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    by_cases h0 : 𝓕 u ζ = 0
    · simp [h0]
    · have hz0 : |inner ℝ (ev 0) ζ| < 2 * a := by
        by_contra hc; rw [not_lt] at hc
        exact h0 (by rw [hFu, phiB_div_eq_zero ha hc]; simp)
      have hz1 : |inner ℝ (ev 1) ζ| < 2 * b := by
        by_contra hc; rw [not_lt] at hc
        exact h0 (by rw [hFu, phiB_div_eq_zero hb hc]; simp)
      have e0 : phiB (inner ℝ (ev 0) (ξ - ζ) / (2 * μ)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 0) ξ) (inner ℝ (ev 0) ζ)
        linarith [hξ.1]
      have e1 : phiB (inner ℝ (ev 1) (ξ - ζ) / (2 * l)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 1) ξ) (inner ℝ (ev 1) ζ)
        linarith [hξ.2]
      show 𝓕 u ζ * 𝓕 h (ξ - ζ) = 𝓕 u ζ * 𝓕 hn (ξ - ζ)
      rw [hFn, e0, e1]; simp
  -- Step B: Plancherel and the sup bound.
  have hp1 : Integrable (fun x => u x * hn x) :=
    hn1.bdd_mul (c := (∫ y, ‖L y‖) * M) hu.aestronglyMeasurable
      (Filter.Eventually.of_forall huM)
  have hp2 : MemLp (fun x => u x * hn x) 2 := by
    refine memLp_two_of_bound hp1 (M := (∫ y, ‖L y‖) * M * ((∫ y, ‖W y‖) * Mh)) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul (huM x) (hnM x) (norm_nonneg _) ((norm_nonneg _).trans (huM x))
  have hn2 : MemLp hn 2 := memLp_two_of_bound hn1 hnM
  calc ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => u x * h x) ξ‖ₑ ^ 2
      = ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => u x * hn x) ξ‖ₑ ^ 2 :=
        setLIntegral_congr_fun (measurableSet_boxS μ l) fun ξ hξ => by rw [hA ξ hξ]
    _ ≤ ∫⁻ ξ, ‖𝓕 (fun x => u x * hn x) ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ‖u x * hn x‖ₑ ^ 2 := (lintegral_sq_eq_fourier3 hp1 hp2).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ‖hn x‖ₑ ^ 2 := by
        refine lintegral_mono fun x => ?_
        rw [eNorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (huM x) 2)
    _ = ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ∫⁻ x, ‖hn x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ∫⁻ η, ‖𝓕 hn η‖ₑ ^ 2 := by
        rw [lintegral_sq_eq_fourier3 hn1 hn2]
    _ ≤ ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) *
          ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (zero_le')
        rw [← lintegral_indicator (measurableSet_boxS _ _)]
        refine lintegral_mono fun η => ?_
        rw [hFn, eNorm_mul]
        set c : ℝ := phiB (inner ℝ (ev 0) η / (2 * μ)) * phiB (inner ℝ (ev 1) η / (2 * l))
        by_cases hη : η ∈ boxS (4 * μ) (4 * l)
        · rw [Set.indicator_of_mem hη]
          have hb : ‖(c : ℂ)‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (phiB_nonneg _) (phiB_nonneg _)), ← ENNReal.ofReal_one]
            have h11 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) η / (2 * μ)))
              (phiB_le_one (inner ℝ (ev 1) η / (2 * l))) (phiB_nonneg _) zero_le_one
            rw [one_mul] at h11
            exact ENNReal.ofReal_le_ofReal h11
          calc (‖(c : ℂ)‖ₑ * ‖𝓕 h η‖ₑ) ^ 2 ≤ (1 * ‖𝓕 h η‖ₑ) ^ 2 := by gcongr
            _ = ‖𝓕 h η‖ₑ ^ 2 := by rw [one_mul]
        · rw [Set.indicator_of_notMem hη]
          have hz : c = 0 := by
            simp only [boxS, Set.mem_ofPred_eq, not_and_or, not_le] at hη
            rcases hη with hη | hη
            · simp only [c]
              rw [phiB_div_eq_zero (t := inner ℝ (ev 0) η) (by positivity) (by linarith),
                zero_mul]
            · simp only [c]
              rw [phiB_div_eq_zero (t := inner ℝ (ev 1) η) (by positivity) (by linarith),
                mul_zero]
          rw [hz]; simp

theorem continuous_fourier3 {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- the plane cut-off at scale `K`. -/
def cutS (K : ℝ) (f : R3 → ℂ) : R3 → ℂ := planeConv (scaleK K K kB kB) f

/-- `𝓕(S_{2^N} f · h) → 𝓕(f h)` pointwise. -/
theorem tendsto_fourier_cutS {f h : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hh1 : Integrable h) (ξ : R3) :
    Filter.Tendsto (fun N : ℕ => 𝓕 (fun x => cutS (2 ^ N) f x * h x) ξ) Filter.atTop
      (nhds (𝓕 (fun x => f x * h x) ξ)) := by
  unfold cutS
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hFf : Integrable (𝓕 f) := integrable_fourier_cc hf hfc
  have hK : ∀ N : ℕ, (0 : ℝ) < 2 ^ N := fun N => by positivity
  have hW : ∀ N : ℕ, Integrable (scaleK (2 ^ N) (2 ^ N) kB kB) := fun N =>
    integrable_scaleK' (hK N) (hK N) integrable_kB integrable_kB
  have hFu : ∀ (N : ℕ) ζ, 𝓕 (planeConv (scaleK (2 ^ N) (2 ^ N) kB kB) f) ζ =
      ((phiB (inner ℝ (ev 0) ζ / 2 ^ N) *
      phiB (inner ℝ (ev 1) ζ / 2 ^ N) : ℝ) : ℂ) * 𝓕 f ζ := fun N =>
    fourier_planeConv_kB (hK N) (hK N) hf1 hf.continuous.measurable
  have hFu1 : ∀ N : ℕ, Integrable (𝓕 (planeConv (scaleK (2 ^ N) (2 ^ N) kB kB) f)) := by
    intro N
    rw [show 𝓕 (planeConv (scaleK (2 ^ N) (2 ^ N) kB kB) f) = _ from funext (hFu N)]
    refine hFf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · exact (Complex.continuous_ofReal.comp ((contDiff_phiB.continuous.comp (by fun_prop)).mul
        (contDiff_phiB.continuous.comp (by fun_prop)))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phiB_nonneg _)
        (phiB_nonneg _))]
      simpa using mul_le_mul (phiB_le_one _) (phiB_le_one _) (phiB_nonneg _) zero_le_one
  have e : ∀ N : ℕ, 𝓕 (fun x => planeConv (scaleK (2 ^ N) (2 ^ N) kB kB) f x * h x) ξ =
      ∫ ζ, ((phiB (inner ℝ (ev 0) ζ / 2 ^ N) * phiB (inner ℝ (ev 1) ζ / 2 ^ N) : ℝ) : ℂ) *
        𝓕 f ζ * 𝓕 h (ξ - ζ) := by
    intro N
    rw [fourier_mul_eq_integral (continuous_planeConv (hW N) hf.continuous hMf)
      (integrable_planeConv (hW N) (measurable_scaleK measurable_kB measurable_kB) hf1
        hf.continuous.measurable) (hFu1 N) hh1]
    simp_rw [hFu N]
  simp_rw [e]
  rw [fourier_mul_eq_integral hf.continuous hf1 hFf hh1]
  have hFh : Continuous (𝓕 h) := continuous_fourier3 hh1
  refine tendsto_integral_of_dominated_convergence (fun ζ => ‖𝓕 f ζ‖ * ∫ x, ‖h x‖)
    (fun N => ?_) (hFf.norm.mul_const _) (fun N => Filter.Eventually.of_forall fun ζ => ?_)
    (Filter.Eventually.of_forall fun ζ => ?_)
  · exact ((Complex.continuous_ofReal.comp ((contDiff_phiB.continuous.comp (by fun_prop)).mul
      (contDiff_phiB.continuous.comp (by fun_prop)))).mul (continuous_fourier3 hf1)).mul
      (hFh.comp (continuous_const.sub continuous_id)) |>.aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (phiB_nonneg _) (phiB_nonneg _))]
    have h1 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) ζ / 2 ^ N))
      (phiB_le_one (inner ℝ (ev 1) ζ / 2 ^ N)) (phiB_nonneg _) zero_le_one
    rw [one_mul] at h1
    have h2 : ‖𝓕 h (ξ - ζ)‖ ≤ ∫ x, ‖h x‖ := Real.norm_fourier_le_integral_norm h _
    calc _ ≤ 1 * ‖𝓕 f ζ‖ * ‖𝓕 h (ξ - ζ)‖ := by gcongr
      _ ≤ ‖𝓕 f ζ‖ * ∫ x, ‖h x‖ := by rw [one_mul]; gcongr
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN0⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop
      (max |inner ℝ (ev 0) ζ| |inner ℝ (ev 1) ζ|) |>.exists_forall_of_atTop
    filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    have hb := hN0 N hN
    rw [phiB_div_eq_one (hK N) ((le_max_left _ _).trans hb),
      phiB_div_eq_one (hK N) ((le_max_right _ _).trans hb)]
    simp

/-- Fatou: a bound for all large cut-offs passes to the limit. -/
theorem lintegral_box_le_of_cutS {f h : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (S : Set R3) {B : ℝ≥0∞} (N0 : ℕ)
    (hB : ∀ N, N0 ≤ N → ∫⁻ ξ in S, ‖𝓕 (fun x => cutS (2 ^ N) f x * h x) ξ‖ₑ ^ 2 ≤ B) :
    ∫⁻ ξ in S, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤ B := by
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hm : ∀ N : ℕ, AEMeasurable (fun ξ => ‖𝓕 (fun x => cutS (2 ^ N) f x * h x) ξ‖ₑ ^ 2)
      (volume.restrict S) := by
    intro N
    have hK : (0 : ℝ) < 2 ^ N := by positivity
    have hW : Integrable (scaleK (2 ^ N) (2 ^ N) kB kB) :=
      integrable_scaleK' hK hK integrable_kB integrable_kB
    have hp : Integrable (fun x => cutS (2 ^ N) f x * h x) :=
      hh1.bdd_mul (c := (∫ y, ‖scaleK (2 ^ N) (2 ^ N) kB kB y‖) * Mf)
        (continuous_planeConv hW hf.continuous hMf).aestronglyMeasurable
        (Filter.Eventually.of_forall (norm_planeConv_le hW hMf))
    exact ((continuous_fourier3 hp).measurable.eNorm.pow_const 2).aemeasurable
  calc ∫⁻ ξ in S, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2
      = ∫⁻ ξ in S, Filter.liminf (fun N : ℕ =>
          ‖𝓕 (fun x => cutS (2 ^ N) f x * h x) ξ‖ₑ ^ 2) Filter.atTop := by
        refine lintegral_congr fun ξ => ?_
        have := ((ENNReal.continuous_pow 2).tendsto _).comp
          (tendsto_fourier_cutS hf hfc hh1 ξ).eNorm
        exact this.liminf_eq.symm
    _ ≤ Filter.liminf (fun N : ℕ => ∫⁻ ξ in S,
          ‖𝓕 (fun x => cutS (2 ^ N) f x * h x) ξ‖ₑ ^ 2) Filter.atTop :=
        lintegral_liminf_le' hm
    _ ≤ B := Filter.liminf_le_of_frequently_le'
        (Filter.Eventually.frequently (Filter.eventually_atTop.2 ⟨N0, hB⟩))

theorem geom_two_rpow_le {σ : ℝ} (hσ : 0 < σ) (R : ℕ) :
    ∑ r ∈ Finset.range R, (2 : ℝ) ^ (-σ * r) ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-σ) := by positivity
  have hq1 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have e : ∀ r : ℕ, (2 : ℝ) ^ (-σ * r) = ((2 : ℝ) ^ (-σ)) ^ r := fun r => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  simp_rw [e]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := R) hq0 hq1
  rw [← Finset.range_eq_Ico, pow_zero] at this
  simpa [one_div] using this

/-- weighted Cauchy–Schwarz for a low piece, `D` middle pieces and `R` high pieces. -/
theorem sq_split_le {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ)
    (hy : ∀ k, 0 ≤ y k) (D R : ℕ) :
    (x + ∑ k ∈ Finset.range (D + R), y k) ^ 2 ≤
      3 * x ^ 2 + 3 * D * ∑ k ∈ Finset.range D, y k ^ 2 +
        3 * (1 - (2 : ℝ) ^ (-σ))⁻¹ *
          ∑ r ∈ Finset.range R, (2 : ℝ) ^ (σ * r) * y (D + r) ^ 2 := by
  rw [Finset.sum_range_add]
  set Y := ∑ k ∈ Finset.range D, y k
  set Z := ∑ r ∈ Finset.range R, y (D + r)
  have hY : Y ^ 2 ≤ D * ∑ k ∈ Finset.range D, y k ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range D) (f := y)
  have hZ : Z ^ 2 ≤ (∑ r ∈ Finset.range R, (2 : ℝ) ^ (-σ * r)) *
      ∑ r ∈ Finset.range R, (2 : ℝ) ^ (σ * r) * y (D + r) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R)
      (fun r : ℕ => (2 : ℝ) ^ (-σ * r / 2)) (fun r : ℕ => (2 : ℝ) ^ (σ * r / 2) * y (D + r))
    have e1 : ∀ r : ℕ, (2 : ℝ) ^ (-σ * r / 2) * ((2 : ℝ) ^ (σ * r / 2) * y (D + r)) =
        y (D + r) := fun r => by
      rw [← mul_assoc, ← Real.rpow_add two_pos]; ring_nf; simp
    have e2 : ∀ r : ℕ, ((2 : ℝ) ^ (-σ * r / 2)) ^ 2 = (2 : ℝ) ^ (-σ * r) := fun r => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
    have e3 : ∀ r : ℕ, ((2 : ℝ) ^ (σ * r / 2) * y (D + r)) ^ 2 =
        (2 : ℝ) ^ (σ * r) * y (D + r) ^ 2 := fun r => by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
    simp_rw [e1, e2, e3] at this
    exact this
  have hW : 0 ≤ ∑ r ∈ Finset.range R, (2 : ℝ) ^ (σ * r) * y (D + r) ^ 2 :=
    Finset.sum_nonneg fun r _ => by positivity
  have hZ' := hZ.trans (mul_le_mul_of_nonneg_right (geom_two_rpow_le hσ R) hW)
  nlinarith [sq_nonneg (x - Y), sq_nonneg (Y - Z), sq_nonneg (x - Z)]

theorem ofReal_norm_sq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem enorm_split_le {σ : ℝ} (hσ : 0 < σ) (a : ℂ) (b : ℕ → ℂ) (D R : ℕ) :
    ‖a + ∑ k ∈ Finset.range (D + R), b k‖ₑ ^ 2 ≤
      3 * ‖a‖ₑ ^ 2 + 3 * (D : ℝ≥0∞) * ∑ k ∈ Finset.range D, ‖b k‖ₑ ^ 2 +
        3 * ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹ *
          ∑ r ∈ Finset.range R, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) * ‖b (D + r)‖ₑ ^ 2 := by
  have hr := sq_split_le hσ (norm_nonneg a) (fun k => ‖b k‖) (fun _ => norm_nonneg _) D R
  have h1 : ‖a + ∑ k ∈ Finset.range (D + R), b k‖ ≤ ‖a‖ + ∑ k ∈ Finset.range (D + R), ‖b k‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hr
  have hG : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
    have : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact inv_nonneg.2 (by linarith)
  rw [← ofReal_norm_sq]
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  have hA : 0 ≤ ∑ k ∈ Finset.range D, ‖b k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ ∑ r ∈ Finset.range R, (2 : ℝ) ^ (σ * r) * ‖b (D + r)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ofReal_norm_sq]
  have e4 : ENNReal.ofReal (3 * (1 - (2 : ℝ) ^ (-σ))⁻¹) =
      3 * ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [e4, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  simp_rw [ofReal_norm_sq]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm_sq]

theorem cutS_telescope {f : R3 → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (i n : ℕ) (x : R3) :
    cutS (2 ^ (i + n) / 8) f x =
      cutS (2 ^ i / 8) f x + ∑ k ∈ Finset.range n, planeConv (lpK (2 ^ (i + k) / 4)) f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc (cutS _ f x), ← ih,
      planeConv_lpK_eq (by positivity) hf hM]
    have e1 : (2 : ℝ) ^ (i + (n + 1)) / 8 = 2 ^ (i + n) / 4 := by
      rw [← add_assoc, pow_succ]; ring
    have e2 : (2 : ℝ) ^ (i + n) / 4 / 2 = 2 ^ (i + n) / 8 := by ring
    rw [e2]; unfold cutS; rw [e1]; ring

theorem fourier_add_sum {u : R3 → ℂ} {v : ℕ → R3 → ℂ} (n : ℕ) (hu : Integrable u)
    (hv : ∀ k, Integrable (v k)) (ξ : R3) :
    𝓕 (fun x => u x + ∑ k ∈ Finset.range n, v k x) ξ =
      𝓕 u ξ + ∑ k ∈ Finset.range n, 𝓕 (v k) ξ := by
  simp only [Real.fourier_eq, smul_add, Finset.smul_sum]
  rw [integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hu)
    (integrable_finsetSum _ fun k _ => (Real.fourierIntegral_convergent_iff ξ).2 (hv k)),
    integral_finsetSum _ fun k _ => (Real.fourierIntegral_convergent_iff ξ).2 (hv k)]

/-- **Per-box decomposition**: `f = S_{μ/8} f + Σ_{mid} P_κ f + Σ_{high} P_κ f` on the Fourier
side of a product, with weighted Cauchy–Schwarz (box `(2^i, 2^j)`, `i ≤ j`). -/
theorem lintegral_box_decomp_le {σ : ℝ} (hσ : 0 < σ) {i j : ℕ} (hij : i ≤ j) {f h : R3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (S : Set R3) :
    ∫⁻ ξ in S, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
      3 * (∫⁻ ξ in S, ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2) +
      3 * ((j + 6 - i : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (j + 6 - i),
        (∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2) +
      3 * ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑' r : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
        ∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (j + 4 + r))) f x * h x) ξ‖ₑ ^ 2 := by
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  have hint : ∀ K : ℝ × ℝ → ℂ, Integrable K → Integrable (fun x => planeConv K f x * h x) :=
    fun K hK => hh1.bdd_mul (c := (∫ y, ‖K y‖) * Mf)
      (continuous_planeConv hK hf.continuous hMf).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_planeConv_le hK hMf))
  have hmeas : ∀ K : ℝ × ℝ → ℂ, Integrable K →
      Measurable (fun ξ => ‖𝓕 (fun x => planeConv K f x * h x) ξ‖ₑ ^ 2) :=
    fun K hK => (continuous_fourier3 (hint K hK)).measurable.eNorm.pow_const 2
  have hP : ∀ k : ℕ, Integrable (lpK (2 ^ (i + k) / 4 : ℝ)) := fun k =>
    integrable_lpK (by positivity)
  have hL : Integrable (scaleK (2 ^ i / 8 : ℝ) (2 ^ i / 8) kB kB) :=
    integrable_scaleK' (by positivity) (by positivity) integrable_kB integrable_kB
  refine lintegral_box_le_of_cutS hf hfc hh hhc S (j + 3) fun N hN => ?_
  set D := j + 6 - i
  obtain ⟨R, hR⟩ : ∃ R, N + 3 - i = D + R := ⟨N + 3 - i - D, by omega⟩
  have hcut : (fun x => cutS (2 ^ N) f x * h x) = fun x => cutS (2 ^ i / 8) f x * h x +
      ∑ k ∈ Finset.range (D + R), planeConv (lpK (2 ^ (i + k) / 4)) f x * h x := by
    funext x
    have e : (2 : ℝ) ^ N = 2 ^ (i + (D + R)) / 8 := by
      rw [show i + (D + R) = N + 3 by omega, pow_add]; norm_num
    rw [e, cutS_telescope hf.continuous hMf i (D + R) x, add_mul, Finset.sum_mul]
  rw [hcut]
  have hF : ∀ ξ, 𝓕 (fun x => cutS (2 ^ i / 8) f x * h x +
      ∑ k ∈ Finset.range (D + R), planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ =
      𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ + ∑ k ∈ Finset.range (D + R),
        𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ := fun ξ =>
    fourier_add_sum (u := fun x => cutS (2 ^ i / 8) f x * h x)
      (v := fun k x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) (D + R) (hint _ hL)
      (fun k => hint _ (hP k)) ξ
  simp_rw [hF]
  set G := ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹
  calc ∫⁻ ξ in S, ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ + ∑ k ∈ Finset.range (D + R),
        𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ in S, (3 * ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2 +
          3 * (D : ℝ≥0∞) * ∑ k ∈ Finset.range D,
            ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2 +
          3 * G * ∑ r ∈ Finset.range R, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
            ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + (D + r)) / 4)) f x * h x) ξ‖ₑ ^ 2) :=
        lintegral_mono fun ξ => enorm_split_le hσ _ _ D R
    _ = 3 * (∫⁻ ξ in S, ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2) +
          3 * (D : ℝ≥0∞) * ∑ k ∈ Finset.range D,
            (∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2) +
          3 * G * ∑ r ∈ Finset.range R, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
            ∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + (D + r)) / 4)) f x * h x) ξ‖ₑ ^ 2 := by
        have m0 : Measurable fun ξ => ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2 :=
          hmeas _ hL
        have m1 : ∀ k : ℕ, Measurable fun ξ =>
            ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2 :=
          fun k => hmeas _ (hP k)
        have mS : Measurable fun ξ => ∑ k ∈ Finset.range D,
            ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2 :=
          Finset.measurable_sum _ fun k _ => m1 k
        have mT : Measurable fun ξ => ∑ r ∈ Finset.range R, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
            ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + (D + r)) / 4)) f x * h x) ξ‖ₑ ^ 2 :=
          Finset.measurable_sum _ fun r _ => (m1 (D + r)).const_mul _
        have mA : Measurable fun ξ =>
            3 * ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2 + 3 * (D : ℝ≥0∞) *
              ∑ k ∈ Finset.range D,
                ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2 :=
          (m0.const_mul _).add (mS.const_mul _)
        rw [lintegral_add_left mA, lintegral_add_left (m0.const_mul _), lintegral_const_mul _ m0,
          lintegral_const_mul _ mS, lintegral_finsetSum _ fun k _ => m1 k,
          lintegral_const_mul _ mT,
          lintegral_finsetSum _ fun r _ => (m1 (D + r)).const_mul _]
        congr 2
        exact Finset.sum_congr rfl fun r _ => lintegral_const_mul _ (m1 (D + r))
    _ ≤ _ := by
        gcongr
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
          (ENNReal.sum_le_tsum (Finset.range R))
        have e : (2 : ℝ) ^ (i + (D + r)) / 4 = 2 ^ (j + 4 + r) := by
          rw [show i + (D + r) = j + 4 + r + 2 by omega, pow_add]; norm_num
        rw [e]

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
