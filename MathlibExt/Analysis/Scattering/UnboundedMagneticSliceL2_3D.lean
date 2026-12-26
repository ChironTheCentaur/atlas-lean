/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D

/-!
# MS3d-P4: the `L^∞ L²_{Ue}` norm (slices of a compactly supported function)

Haberman's `‖A‖_{L^∞L²_{Ue}}` is the sup over planes parallel to `span(Ue₁, Ue₂)` of the `L²`
norm on the plane. For continuous `f` vanishing off a ball and `σ > 1/3`:

* `lintegral_plane_sq_rpow_le`: `(∫_ℂ |f(x − P w)|² dw)³ ≤ C · (∫|f|³ + slobD σ f)²` for every
  linear isometry `P : ℂ → ℝ³` and every `x` (so for every frame and every parallel plane);
* `lintegral_plane_sq_rpow_le_slobNorm`: the same with `C · slobNorm σ f ^ 6`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open Filter Topology

theorem lintegral_plane_sq_rpow_le {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * Qf σ f ^ (2 : ℝ) := by
  obtain ⟨Cs, hCs, hs⟩ := lintegral_plane_rpow_three_le hσ
  set V := (volume : Measure ℂ) (closedBall 0 (2 * ρ))
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨Cs ^ (2 : ℝ) * V, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCs) hV, fun f hf hfρ P x => ?_⟩
  by_cases hex : ∃ w0 : ℂ, ‖x - P w0‖ ≤ ρ
  · obtain ⟨w0, hw0⟩ := hex
    set B := closedBall w0 (2 * ρ)
    have hB : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) =
        B.indicator 1 w * ‖f (x - P w)‖ₑ ^ (2 : ℝ) := fun w => by
      by_cases hw : w ∈ B
      · simp [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, zero_mul]
        have hfar : ρ < ‖x - P w‖ := by
          by_contra hle; push Not at hle
          apply hw
          rw [mem_closedBall, dist_eq_norm, ← P.norm_map, map_sub]
          have : P w - P w0 = (x - P w0) - (x - P w) := by abel
          rw [this]; linarith [norm_sub_le (x - P w0) (x - P w)]
        rw [hfρ _ hfar]; simp
    have hm1 : AEMeasurable (B.indicator (1 : ℂ → ℝ≥0∞)) volume :=
      (measurable_one.indicator measurableSet_closedBall).aemeasurable
    have hm2 : AEMeasurable (fun w : ℂ => ‖f (x - P w)‖ₑ ^ (2 : ℝ)) volume :=
      ((hf.comp (continuous_const.sub P.continuous)).measurable.eNorm.pow_const _).aemeasurable
    have hH := lintegral_mul_rpow_three_le volume hm1 hm2
    simp_rw [← hB] at hH
    have hpow : ∀ w : ℂ, (‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = ‖f (x - P w)‖ₑ ^ (3 : ℝ) :=
      fun w => by rw [← ENNReal.rpow_mul]; norm_num
    have hind : ∫⁻ w, B.indicator (1 : ℂ → ℝ≥0∞) w ^ (3 : ℝ) = V := by
      have : ∀ w, B.indicator (1 : ℂ → ℝ≥0∞) w ^ (3 : ℝ) = B.indicator 1 w := fun w => by
        by_cases hw : w ∈ B <;> simp [hw]
      simp_rw [this]
      rw [lintegral_indicator_one measurableSet_closedBall]
      exact Measure.addHaar_closedBall_center volume w0 (2 * ρ)
    simp_rw [hpow] at hH
    rw [hind] at hH
    refine hH.trans ?_
    rw [mul_comm (Cs ^ (2 : ℝ)) V, mul_assoc, mul_comm V]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (hs f hf P x) (by norm_num)
  · push Not at hex
    have h0 : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
      rw [hfρ _ (hex w)]; simp
    simp [h0]

theorem Qf_le_two_slobNorm (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    Qf σ f ≤ 2 * slobNorm σ f ^ (3 : ℝ) := add_le_two_slobNorm σ hf

/-- **`L^∞L²_{Ue}` bound in MS0's norm.** -/
theorem lintegral_plane_sq_rpow_le_slobNorm {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * slobNorm σ f ^ (6 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_sq_rpow_le hσ ρ
  refine ⟨C * 4, ENNReal.mul_ne_top hC (by norm_num), fun f hf hfρ P x => ?_⟩
  refine (hb f hf hfρ P x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc Qf σ f ^ (2 : ℝ) ≤ (2 * slobNorm σ f ^ (3 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (Qf_le_two_slobNorm σ hf.aestronglyMeasurable) (by norm_num)
    _ = 4 * slobNorm σ f ^ (6 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

/-! ## Every `A ∈ L¹ ∩ L³` with compact support: the bound on almost every plane -/

/-- A null set meets almost every translate of a plane in a null set. -/
theorem ae_ae_notMem_of_null (P : ℂ →ₗᵢ[ℝ] R3) {E : Set R3} (hE : MeasurableSet E)
    (h0 : volume E = 0) : ∀ᵐ x : R3, ∀ᵐ w : ℂ, x - P w ∉ E := by
  have hm : Measurable fun q : R3 × ℂ => E.indicator (1 : R3 → ℝ≥0∞) (q.1 - P q.2) :=
    (measurable_one.indicator hE).comp (measurable_fst.sub (P.continuous.measurable.comp
      measurable_snd))
  have hzero : ∫⁻ x : R3, ∫⁻ w : ℂ, E.indicator (1 : R3 → ℝ≥0∞) (x - P w) = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have : ∀ w : ℂ, ∫⁻ x : R3, E.indicator (1 : R3 → ℝ≥0∞) (x - P w) = 0 := fun w => by
      simp_rw [sub_eq_add_neg]
      rw [lintegral_add_right_eq_self (fun x => E.indicator (1 : R3 → ℝ≥0∞) x) (-(P w)),
        lintegral_indicator_one hE, h0]
    simp [this]
  have h1 := (lintegral_eq_zero_iff (hm.lintegral_prod_right')).1 hzero
  filter_upwards [h1] with x hx
  have hmx : Measurable fun w : ℂ => E.indicator (1 : R3 → ℝ≥0∞) (x - P w) :=
    (measurable_one.indicator hE).comp (measurable_const.sub P.continuous.measurable)
  filter_upwards [(lintegral_eq_zero_iff hmx).1 hx] with w hw
  intro hmem
  simp [indicator_of_mem hmem] at hw

theorem mollR_eq_convK (ε : ℝ) (f : R3 → ℂ) : mollR ε f = convK (mollK ε) f := by
  funext x
  rw [convK_eq_sub, mollR, convolution_def]
  rfl

theorem lintegral_enorm_mollK (ε : ℝ) : ∫⁻ z, ‖mollK ε z‖ₑ = 1 := by
  have hi : Integrable (mollK ε) :=
    (contDiff_mollK ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollK ε)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, integral_norm_mollK, ENNReal.ofReal_one]

theorem Qf_mollR_le (ε : ℝ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (σ : ℝ) :
    Qf σ (mollR ε f) ≤ Qf σ f := by
  obtain ⟨B, hB⟩ := (contDiff_mollK ε).continuous.bounded_above_of_compact_support
    (hasCompactSupport_mollK ε)
  have hint : ∀ a, Integrable (fun z => mollK ε z * f (a - z)) := fun a =>
    (hf.comp_sub_left a).bdd_mul (contDiff_mollK ε).continuous.aestronglyMeasurable
      (Eventually.of_forall hB)
  rw [mollR_eq_convK]
  calc Qf σ (convK (mollK ε) f) ≤ (∫⁻ z, ‖mollK ε z‖ₑ) ^ (3 : ℝ) * Qf σ f :=
        Qf_convK_le (contDiff_mollK ε).continuous.measurable hfm σ hint
    _ = Qf σ f := by rw [lintegral_enorm_mollK, ENNReal.one_rpow, one_mul]

/-- **`L^∞L²_{Ue}` for every compactly supported `A ∈ L¹ ∩ L³`** (essential sup over the parallel
planes): for almost every `x`, `(∫_ℂ |A(x − P w)|² dw)³ ≤ C · (∫|A|³ + slobD σ A)²`. -/
theorem ae_lintegral_plane_sq_rpow_le {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : R3 → ℂ, Integrable A → Measurable A → MemLp A 3 volume →
      (∀ z, ρ < ‖z‖ → A z = 0) → ∀ P : ℂ →ₗᵢ[ℝ] R3, ∀ᵐ x : R3,
        (∫⁻ w : ℂ, ‖A (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * Qf σ A ^ (2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_sq_rpow_le hσ (ρ + 1)
  refine ⟨C, hC, fun A hAi hAm hA3 hAρ P => ?_⟩
  set B := C * Qf σ A ^ (2 : ℝ)
  -- a sequence of mollifications converging almost everywhere
  have hT := tendsto_eLpNorm_mollR_sub (p := 3) (by norm_num) (by norm_num) hA3
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hT).exists_seq_tendsto_ae'
  have hpos : ∀ᶠ i in atTop, 0 < ns i := hns.eventually self_mem_nhdsWithin
  have hlt1 : ∀ᶠ i in atTop, ns i < 1 :=
    (tendsto_nhdsWithin_iff.1 hns).1.eventually (gt_mem_nhds one_pos)
  -- the bound for the mollified functions, uniformly in the point
  have hAloc : LocallyIntegrable A volume := hAi.locallyIntegrable
  have hsupp : ∀ᵐ y ∂volume, y ∉ closedBall (0 : R3) ρ → A y = 0 :=
    Eventually.of_forall fun y hy => hAρ y (by simpa using hy)
  have hbd : ∀ᶠ i in atTop, ∀ x : R3,
      ∫⁻ w : ℂ, ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ) ≤ B ^ (1 / (3 : ℝ)) := by
    filter_upwards [hpos, hlt1] with i hi0 hi1 x
    have hv : ∀ z, ρ + 1 < ‖z‖ → mollR (ns i) A z = 0 := fun z hz =>
      mollR_eq_zero hi0 hsupp (by linarith)
    have h3 := hb _ (continuous_mollR _ hAloc) hv P x
    have h4 : (∫⁻ w : ℂ, ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ B :=
      h3.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (Qf_mollR_le _ hAi hAm σ)
        (by norm_num)))
    calc _ = ((∫⁻ w : ℂ, ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h4 (by norm_num)
  -- the exceptional set, and almost every plane avoiding it
  set E := toMeasurable volume
    {y : R3 | ¬ Tendsto (fun i => mollR (ns i) A y) atTop (𝓝 (A y))}
  have hE0 : volume E = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  filter_upwards [ae_ae_notMem_of_null P (measurableSet_toMeasurable _ _) hE0] with x hx
  have hconv : ∀ᵐ w : ℂ, Tendsto (fun i => ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (‖A (x - P w)‖ₑ ^ (2 : ℝ))) := by
    filter_upwards [hx] with w hw
    have ht : Tendsto (fun i => mollR (ns i) A (x - P w)) atTop (𝓝 (A (x - P w))) := by
      by_contra hn; exact hw (subset_toMeasurable _ _ hn)
    exact ((continuous_eNorm.tendsto _).comp ht).ennrpow_const _
  have hmeas : ∀ i, Measurable fun w : ℂ => ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ) := fun i =>
    (((continuous_mollR _ hAloc).comp (continuous_const.sub P.continuous)).measurable.eNorm
      ).pow_const _
  have hF : ∫⁻ w : ℂ, ‖A (x - P w)‖ₑ ^ (2 : ℝ) ≤ B ^ (1 / (3 : ℝ)) := by
    calc ∫⁻ w : ℂ, ‖A (x - P w)‖ₑ ^ (2 : ℝ)
        = ∫⁻ w : ℂ, liminf (fun i => ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_congr_ae (hconv.mono fun w hw => hw.liminf_eq.symm)
      _ ≤ liminf (fun i => ∫⁻ w : ℂ, ‖mollR (ns i) A (x - P w)‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_liminf_le hmeas
      _ ≤ _ := liminf_le_of_frequently_le' (hbd.mono fun i hi => hi x).frequently
  calc _ ≤ (B ^ (1 / (3 : ℝ))) ^ (3 : ℝ) := ENNReal.rpow_le_rpow hF (by norm_num)
    _ = B := by rw [← ENNReal.rpow_mul]; norm_num

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
