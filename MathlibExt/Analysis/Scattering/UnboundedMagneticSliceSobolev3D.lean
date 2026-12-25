/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseBound3D
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Slice Sobolev bound (MS3b)

Second piece of Lemma U1(ii) (Theorem A, `A` real): for `σ > 1/3`, a continuous `f : ℝ³ → ℂ` has
`L³` norm on every affine plane `x + range P` bounded by its `W^{σ,3}` (Slobodeckij) norm, uniformly
in the plane. Route: ball averages `F_r f y` (no Fourier, no trace theory); `f y = lim F_{2^{-k}}`,
the dyadic steps are bounded by the difference double integral, and the plane integral of a step
costs `r^{3σ-1}` (slice area `r²` against volume `r³`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-- Hölder with exponents `(3, 3/2)`, cubed. -/
theorem lintegral_mul_rpow_three_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g h : α → ℝ≥0∞} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    (∫⁻ x, g x * h x ∂μ) ^ (3 : ℝ) ≤
      (∫⁻ x, h x ^ (3 / 2 : ℝ) ∂μ) ^ (2 : ℝ) * ∫⁻ x, g x ^ (3 : ℝ) ∂μ := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]; norm_num
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg hh
  calc (∫⁻ x, g x * h x ∂μ) ^ (3 : ℝ)
      ≤ ((∫⁻ x, g x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
          (∫⁻ x, h x ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ)) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow H (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm]
      norm_num

/-- Jensen for cubes on a set of finite measure, indicator form. -/
theorem lintegral_indicator_rpow_three_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, s.indicator g x ∂μ) ^ (3 : ℝ) ≤
      μ s ^ (2 : ℝ) * ∫⁻ x, s.indicator (fun x => g x ^ (3 : ℝ)) x ∂μ := by
  rw [lintegral_indicator hs, lintegral_indicator hs]
  have H := lintegral_mul_rpow_three_le (μ.restrict s) (g := g) (h := fun _ => 1)
    hg.restrict aemeasurable_const
  simp only [mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at H
  exact H

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Ball average of `f` at `y`, radius `r`. -/
def ballAvg (f : 𝔼 → ℂ) (r : ℝ) (y : 𝔼) : ℂ :=
  (volume.real (closedBall y r))⁻¹ • ∫ a in closedBall y r, f a

theorem volume_closedBall_pos {r : ℝ} (hr : 0 < r) (y : 𝔼) : 0 < volume (closedBall y r) :=
  measure_closedBall_pos _ _ hr

theorem volume_closedBall_ne_top (r : ℝ) (y : 𝔼) : volume (closedBall y r) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

theorem integrableOn_closedBall {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) (r : ℝ) :
    IntegrableOn f (closedBall y r) :=
  hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall y r)

/-- **L3 (step bound, before cubing).** -/
theorem enorm_ballAvg_sub_le {f : 𝔼 → ℂ} (hf : Continuous f) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (y : 𝔼) :
    ‖ballAvg f r y - ballAvg f s y‖ₑ ≤
      (volume (closedBall y r) * volume (closedBall y s))⁻¹ *
        ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ := by
  set μ := volume.restrict (closedBall y r)
  set ν := volume.restrict (closedBall y s)
  have hVr := volume_closedBall_pos hr y
  have hVs := volume_closedBall_pos hs y
  have hVr' := volume_closedBall_ne_top r y
  have hVs' := volume_closedBall_ne_top s y
  set Vr := volume.real (closedBall y r)
  set Vs := volume.real (closedBall y s)
  have hVr0 : 0 < Vr := ENNReal.toReal_pos hVr.ne' hVr'
  have hVs0 : 0 < Vs := ENNReal.toReal_pos hVs.ne' hVs'
  have hfr := integrableOn_closedBall hf y r
  have hfs := integrableOn_closedBall hf y s
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hVr'
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hVs'
  have hin : ∀ a, ∫ b, (f a - f b) ∂ν = Vs • f a - ∫ b, f b ∂ν := by
    intro a
    rw [integral_sub (integrable_const _) hfs, integral_const, measureReal_restrict_apply_univ]
  have hout : ∫ a, (∫ b, (f a - f b) ∂ν) ∂μ = Vs • ∫ a, f a ∂μ - Vr • ∫ b, f b ∂ν := by
    simp_rw [hin]
    have hi : Integrable (fun a => Vs • f a) μ := hfr.smul Vs
    rw [integral_sub hi (integrable_const _),
      integral_smul, integral_const, measureReal_restrict_apply_univ]
  have hkey : ballAvg f r y - ballAvg f s y =
      (Vr * Vs)⁻¹ • ∫ a, (∫ b, (f a - f b) ∂ν) ∂μ := by
    rw [hout, ballAvg, ballAvg, smul_sub, smul_smul, smul_smul]
    have h1 : (Vr * Vs)⁻¹ * Vs = Vr⁻¹ := by field_simp
    have h2 : (Vr * Vs)⁻¹ * Vr = Vs⁻¹ := by field_simp
    rw [h1, h2]
  rw [hkey, enorm_smul]
  have hc : ‖(Vr * Vs)⁻¹‖ₑ = (volume (closedBall y r) * volume (closedBall y s))⁻¹ := by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_mul hVr0.le]
    simp only [Vr, Vs, measureReal_def, ENNReal.ofReal_toReal hVr', ENNReal.ofReal_toReal hVs']
  rw [hc]
  refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans ?_)
  exact lintegral_mono fun a => enorm_integral_le_lintegral_enorm _

/-- **L2 (limit).** -/
theorem tendsto_ballAvg {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) :
    Tendsto (fun r => ballAvg f r y) (𝓝[>] 0) (𝓝 (f y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf y (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hr0 : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
  have hVr := volume_closedBall_pos hr0 y
  have hVr' := volume_closedBall_ne_top r y
  set V := volume.real (closedBall y r)
  have hV0 : 0 < V := ENNReal.toReal_pos hVr.ne' hVr'
  have hfr := integrableOn_closedBall hf y r
  have e : ballAvg f r y - f y = V⁻¹ • ∫ a in closedBall y r, (f a - f y) := by
    rw [integral_sub hfr (integrableOn_const hVr'), setIntegral_const, ballAvg, smul_sub,
      smul_smul, inv_mul_cancel₀ hV0.ne', one_smul]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hV0]
  have hb : ‖∫ a in closedBall y r, (f a - f y)‖ ≤ ε / 2 * V := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall y r)
      (f := fun a => f a - f y) (C := ε / 2) measure_closedBall_lt_top (fun a ha => by
        show ‖f a - f y‖ ≤ ε / 2
        rw [← dist_eq_norm]
        exact (hδf a (lt_of_le_of_lt (mem_closedBall.1 ha) hrδ)).le)
    simpa [mul_comm] using this
  calc V⁻¹ * ‖∫ a in closedBall y r, (f a - f y)‖ ≤ V⁻¹ * (ε / 2 * V) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem inv_rpow_three_mul_rpow_two {X : ℝ≥0∞} (h0 : X ≠ 0) (ht : X ≠ ⊤) :
    X⁻¹ ^ (3 : ℝ) * X ^ (2 : ℝ) = X⁻¹ := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  have hX : X⁻¹ * X = 1 := ENNReal.inv_mul_cancel h0 ht
  calc X⁻¹ ^ 3 * X ^ 2 = X⁻¹ * (X⁻¹ * X) * (X⁻¹ * X) := by ring
    _ = X⁻¹ := by rw [hX, mul_one, mul_one]

/-- Jensen for cubes on a set, restricted form. -/
theorem setLIntegral_rpow_three_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict s)) :
    (∫⁻ x in s, g x ∂μ) ^ (3 : ℝ) ≤ μ s ^ (2 : ℝ) * ∫⁻ x in s, g x ^ (3 : ℝ) ∂μ := by
  have H := lintegral_mul_rpow_three_le (μ.restrict s) (g := g) (h := fun _ => 1)
    hg aemeasurable_const
  simpa only [mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] using H

theorem measurable_enorm_sub {f : 𝔼 → ℂ} (hf : Continuous f) :
    Measurable (fun p : 𝔼 × 𝔼 => ‖f p.1 - f p.2‖ₑ ^ (3 : ℝ)) :=
  ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm.pow_const _

/-- **L3 (step bound, cubed).** For `s ≤ r`. -/
theorem enorm_ballAvg_sub_rpow_le {f : 𝔼 → ℂ} (hf : Continuous f) {r s : ℝ} (hs : 0 < s)
    (hsr : s ≤ r) (y : 𝔼) :
    ‖ballAvg f r y - ballAvg f s y‖ₑ ^ (3 : ℝ) ≤
      (volume (closedBall y r) * volume (closedBall y s))⁻¹ *
        ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y r, ‖f a - f b‖ₑ ^ (3 : ℝ) := by
  have hr : 0 < r := hs.trans_le hsr
  set Vr := volume (closedBall y r)
  set Vs := volume (closedBall y s)
  have hVr := (volume_closedBall_pos hr y).ne'
  have hVs := (volume_closedBall_pos hs y).ne'
  have hVr' := volume_closedBall_ne_top r y
  have hVs' := volume_closedBall_ne_top s y
  have hm1 : ∀ a, AEMeasurable (fun b => ‖f a - f b‖ₑ) (volume.restrict (closedBall y s)) :=
    fun a => (continuous_const.sub hf).measurable.enorm.aemeasurable
  have hm2 : AEMeasurable (fun a => ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ)
      (volume.restrict (closedBall y r)) :=
    (Measurable.lintegral_prod_right'
      ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm).aemeasurable
  calc ‖ballAvg f r y - ballAvg f s y‖ₑ ^ (3 : ℝ)
      ≤ ((Vr * Vs)⁻¹ * ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow (enorm_ballAvg_sub_le hf hr hs y) (by norm_num)
    _ = (Vr * Vs)⁻¹ ^ (3 : ℝ) *
          (∫⁻ a in closedBall y r, ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ) ^ (3 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ (Vr * Vs)⁻¹ ^ (3 : ℝ) * (Vr ^ (2 : ℝ) *
          ∫⁻ a in closedBall y r, (∫⁻ b in closedBall y s, ‖f a - f b‖ₑ) ^ (3 : ℝ)) :=
        mul_le_mul' le_rfl (setLIntegral_rpow_three_le _ _ hm2)
    _ ≤ (Vr * Vs)⁻¹ ^ (3 : ℝ) * (Vr ^ (2 : ℝ) *
          ∫⁻ a in closedBall y r, (Vs ^ (2 : ℝ) *
            ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ ^ (3 : ℝ))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (lintegral_mono fun a => setLIntegral_rpow_three_le _ _ (hm1 a)))
    _ = (Vr * Vs)⁻¹ ^ (3 : ℝ) * (Vr * Vs) ^ (2 : ℝ) *
          ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ ^ (3 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVs'),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring
    _ = (Vr * Vs)⁻¹ *
          ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y s, ‖f a - f b‖ₑ ^ (3 : ℝ) := by
        rw [inv_rpow_three_mul_rpow_two (mul_ne_zero hVr hVs) (ENNReal.mul_ne_top hVr' hVs')]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono fun a =>
          lintegral_mono_set (closedBall_subset_closedBall hsr))

/-- **L5 (base, pointwise).** -/
theorem enorm_ballAvg_rpow_le {f : 𝔼 → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (y : 𝔼) :
    ‖ballAvg f r y‖ₑ ^ (3 : ℝ) ≤
      (volume (closedBall y r))⁻¹ * ∫⁻ a in closedBall y r, ‖f a‖ₑ ^ (3 : ℝ) := by
  set V := volume (closedBall y r)
  have hV := (volume_closedBall_pos hr y).ne'
  have hV' := volume_closedBall_ne_top r y
  have h1 : ‖ballAvg f r y‖ₑ ≤ V⁻¹ * ∫⁻ a in closedBall y r, ‖f a‖ₑ := by
    rw [ballAvg, enorm_smul, Real.enorm_eq_ofReal (by positivity), measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV hV'), ENNReal.ofReal_toReal hV']
    exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
  calc ‖ballAvg f r y‖ₑ ^ (3 : ℝ) ≤ (V⁻¹ * ∫⁻ a in closedBall y r, ‖f a‖ₑ) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = V⁻¹ ^ (3 : ℝ) * (∫⁻ a in closedBall y r, ‖f a‖ₑ) ^ (3 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ V⁻¹ ^ (3 : ℝ) * (V ^ (2 : ℝ) * ∫⁻ a in closedBall y r, ‖f a‖ₑ ^ (3 : ℝ)) :=
        mul_le_mul' le_rfl (setLIntegral_rpow_three_le _ _ hf.measurable.enorm.aemeasurable)
    _ = _ := by rw [← mul_assoc, inv_rpow_three_mul_rpow_two hV hV']

/-- Indicator of `dist a y ≤ r`, as a function of the pair. -/
def ballInd (r : ℝ) (a y : 𝔼) : ℝ≥0∞ := by classical exact if dist a y ≤ r then 1 else 0

theorem measurable_ballInd (r : ℝ) : Measurable (fun p : 𝔼 × 𝔼 => ballInd r p.1 p.2) := by
  classical
  unfold ballInd
  exact Measurable.ite (measurableSet_le continuous_dist.measurable measurable_const)
    measurable_const measurable_const

theorem Measurable.ballInd' {α : Type*} [MeasurableSpace α] (r : ℝ) {u v : α → 𝔼}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun z => ballInd r (u z) (v z)) := by
  classical
  unfold ballInd
  exact Measurable.ite (measurableSet_le (hu.dist hv) measurable_const)
    measurable_const measurable_const

theorem Measurable.enormSubRpow {α : Type*} [MeasurableSpace α] {f : 𝔼 → ℂ} (hf : Continuous f)
    {u v : α → 𝔼} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => ‖f (u z) - f (v z)‖ₑ ^ (3 : ℝ)) :=
  ((hf.measurable.comp hu).sub (hf.measurable.comp hv)).eNorm.pow_const _

theorem ballInd_of_le {r : ℝ} {a y : 𝔼} (h : dist a y ≤ r) : ballInd r a y = 1 := by
  unfold ballInd; exact if_pos h

theorem ballInd_of_not_le {r : ℝ} {a y : 𝔼} (h : ¬ dist a y ≤ r) : ballInd r a y = 0 := by
  unfold ballInd; exact if_neg h

attribute [irreducible] ballInd

theorem ballInd_le_one (r : ℝ) (a y : 𝔼) : ballInd r a y ≤ 1 := by
  by_cases h : dist a y ≤ r
  · rw [ballInd_of_le h]
  · rw [ballInd_of_not_le h]; exact zero_le

theorem setLIntegral_closedBall_eq (r : ℝ) (y : 𝔼) (ψ : 𝔼 → ℝ≥0∞) :
    ∫⁻ a in closedBall y r, ψ a = ∫⁻ a, ballInd r a y * ψ a := by
  rw [← lintegral_indicator measurableSet_closedBall]
  refine lintegral_congr fun a => ?_
  by_cases h : dist a y ≤ r
  · rw [indicator_of_mem (mem_closedBall.2 h), ballInd_of_le h, one_mul]
  · rw [indicator_of_notMem (fun h' => h (mem_closedBall.1 h')), ballInd_of_not_le h, zero_mul]

/-- The step functional in product form. -/
def stepFun (f : 𝔼 → ℂ) (r : ℝ) (y : 𝔼) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, ballInd r a y * ballInd r b y * ‖f a - f b‖ₑ ^ (3 : ℝ)

theorem setLIntegral_step_eq (f : 𝔼 → ℂ) (r : ℝ) (y : 𝔼) :
    ∫⁻ a in closedBall y r, ∫⁻ b in closedBall y r, ‖f a - f b‖ₑ ^ (3 : ℝ) = stepFun f r y := by
  rw [setLIntegral_closedBall_eq, stepFun]
  refine lintegral_congr fun a => ?_
  rw [setLIntegral_closedBall_eq, ← lintegral_const_mul' _ _
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ballInd_le_one r a y))]
  exact lintegral_congr fun b => by ring

theorem ballInd_eq_sliceSupp (P : ℂ →ₗᵢ[ℝ] 𝔼) (r : ℝ) (x a : 𝔼) (w : ℂ) :
    ballInd r a (x - P w) = (sliceSupp P r (x - a)).indicator 1 w := by
  have e : dist a (x - P w) = ‖x - a - P w‖ := by
    rw [dist_eq_norm, ← norm_neg]; congr 1; abel
  by_cases h : dist a (x - P w) ≤ r
  · have h' : w ∈ sliceSupp P r (x - a) := by change ‖x - a - P w‖ ≤ r; rwa [← e]
    rw [ballInd_of_le h, indicator_of_mem h', Pi.one_apply]
  · have h' : w ∉ sliceSupp P r (x - a) := by
      change ¬ ‖x - a - P w‖ ≤ r; rwa [← e]
    rw [ballInd_of_not_le h, indicator_of_notMem h']

theorem lintegral_ballInd_mul_le (P : ℂ →ₗᵢ[ℝ] 𝔼) (r : ℝ) (x a b : 𝔼) :
    ∫⁻ w, ballInd r a (x - P w) * ballInd r b (x - P w) ≤
      volume (closedBall (0 : ℂ) (2 * r)) * ballInd (2 * r) a b := by
  by_cases hab : dist a b ≤ 2 * r
  · rw [ballInd_of_le hab, mul_one]
    calc ∫⁻ w, ballInd r a (x - P w) * ballInd r b (x - P w)
        ≤ ∫⁻ w, ballInd r a (x - P w) := lintegral_mono fun w => by
          calc _ ≤ ballInd r a (x - P w) * 1 := mul_le_mul' le_rfl (ballInd_le_one _ _ _)
            _ = _ := mul_one _
      _ = volume (sliceSupp P r (x - a)) := by
          simp_rw [ballInd_eq_sliceSupp]
          rw [lintegral_indicator_one (measurableSet_sliceSupp _ _ _)]
      _ ≤ _ := volume_sliceSupp_le _ _ _
  · have h0 : ∀ w, ballInd r a (x - P w) * ballInd r b (x - P w) = 0 := by
      intro w
      by_cases ha : dist a (x - P w) ≤ r
      · have hb : ¬ dist b (x - P w) ≤ r := by
          intro hb; apply hab
          calc dist a b ≤ dist a (x - P w) + dist b (x - P w) := dist_triangle_right _ _ _
            _ ≤ 2 * r := by linarith
        rw [ballInd_of_not_le hb, mul_zero]
      · rw [ballInd_of_not_le ha, zero_mul]
    simp only [h0, lintegral_zero]
    exact zero_le

theorem measurable_stepIntegrand (f : 𝔼 → ℂ) (hf : Continuous f) (P : ℂ →ₗᵢ[ℝ] 𝔼) (r : ℝ)
    (x : 𝔼) :
    Measurable (fun q : (ℂ × 𝔼) × 𝔼 => ballInd r q.1.2 (x - P q.1.1) *
      ballInd r q.2 (x - P q.1.1) * ‖f q.1.2 - f q.2‖ₑ ^ (3 : ℝ)) := by
  have hP : Measurable fun q : (ℂ × 𝔼) × 𝔼 => x - P q.1.1 :=
    (continuous_const.sub (P.continuous.comp (continuous_fst.comp continuous_fst))).measurable
  have h1 : Measurable fun q : (ℂ × 𝔼) × 𝔼 => ballInd r q.1.2 (x - P q.1.1) :=
    Measurable.ballInd' r (measurable_snd.comp measurable_fst) hP
  have h2 : Measurable fun q : (ℂ × 𝔼) × 𝔼 => ballInd r q.2 (x - P q.1.1) :=
    Measurable.ballInd' r measurable_snd hP
  have h3 : Measurable fun q : (ℂ × 𝔼) × 𝔼 => ‖f q.1.2 - f q.2‖ₑ ^ (3 : ℝ) :=
    Measurable.enormSubRpow hf (measurable_snd.comp measurable_fst) measurable_snd
  exact (h1.mul h2).mul h3

/-- **L4 (plane integration of the step functional).** -/
theorem lintegral_stepFun_plane_le {f : 𝔼 → ℂ} (hf : Continuous f) (P : ℂ →ₗᵢ[ℝ] 𝔼) (r : ℝ)
    (x : 𝔼) :
    ∫⁻ w : ℂ, stepFun f r (x - P w) ≤ volume (closedBall (0 : ℂ) (2 * r)) *
      ∫⁻ a, ∫⁻ b, ballInd (2 * r) a b * ‖f a - f b‖ₑ ^ (3 : ℝ) := by
  have hH := measurable_stepIntegrand f hf P r x
  unfold stepFun
  rw [lintegral_lintegral_swap (hH.lintegral_prod_right').aemeasurable]
  have hc : volume (closedBall (0 : ℂ) (2 * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun a => ?_
  have hHa : Measurable (fun q : ℂ × 𝔼 => ballInd r a (x - P q.1) *
      ballInd r q.2 (x - P q.1) * ‖f a - f q.2‖ₑ ^ (3 : ℝ)) :=
    hH.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hHa.aemeasurable, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun b => ?_
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top),
    ← mul_assoc]
  exact mul_le_mul' (lintegral_ballInd_mul_le P r x a b) le_rfl

/-- Kernel comparison on the band `dist a b ≤ ρ`. -/
theorem ballInd_mul_le_kernel {ρ p : ℝ} (hρ : 0 ≤ ρ) (hp : 0 < p) (a b : 𝔼) (g : ℝ≥0∞)
    (hg : a = b → g = 0) :
    ballInd ρ a b * g ≤ ENNReal.ofReal (ρ ^ p) * (g / ‖a - b‖ₑ ^ p) := by
  by_cases hab : dist a b ≤ ρ
  · rw [ballInd_of_le hab, one_mul]
    rcases eq_or_ne a b with rfl | hne
    · simp [hg rfl]
    have hn0 : ‖a - b‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hne
    have hn : ‖a - b‖ₑ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hn0) eNorm_ne_top).ne'
    have ht : ‖a - b‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
    calc g = g / ‖a - b‖ₑ ^ p * ‖a - b‖ₑ ^ p := (ENNReal.div_mul_cancel hn ht).symm
      _ ≤ g / ‖a - b‖ₑ ^ p * ENNReal.ofReal (ρ ^ p) := by
          refine mul_le_mul' le_rfl ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg hρ hp.le, ← ofReal_norm, ← dist_eq_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) hp.le
      _ = _ := mul_comm _ _
  · rw [ballInd_of_not_le hab, zero_mul]; exact zero_le

/-- Dyadic radii. -/
def dyR (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem dyR_pos (k : ℕ) : 0 < dyR k := by unfold dyR; positivity

theorem dyR_succ_le (k : ℕ) : dyR (k + 1) ≤ dyR k := by
  unfold dyR; rw [pow_succ]; have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k; nlinarith

/-- Telescoping pieces: `b 0 = ‖F_1‖`, `b (k+1) = ‖F_{r_k} - F_{r_{k+1}}‖`. -/
def dyPiece (f : 𝔼 → ℂ) (y : 𝔼) : ℕ → ℝ≥0∞
  | 0 => ‖ballAvg f (dyR 0) y‖ₑ
  | k + 1 => ‖ballAvg f (dyR k) y - ballAvg f (dyR (k + 1)) y‖ₑ

theorem enorm_ballAvg_dyR_le (f : 𝔼 → ℂ) (y : 𝔼) (n : ℕ) :
    ‖ballAvg f (dyR n) y‖ₑ ≤ ∑ k ∈ Finset.range (n + 1), dyPiece f y k := by
  induction n with
  | zero => simp [dyPiece]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc ‖ballAvg f (dyR (n + 1)) y‖ₑ
        = ‖ballAvg f (dyR n) y - (ballAvg f (dyR n) y - ballAvg f (dyR (n + 1)) y)‖ₑ := by
          congr 1; abel
      _ ≤ ‖ballAvg f (dyR n) y‖ₑ + dyPiece f y (n + 1) := eNorm_sub_le
      _ ≤ _ := add_le_add ih le_rfl

/-- **L6a (telescoping).** -/
theorem enorm_le_tsum_dyPiece {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) :
    ‖f y‖ₑ ≤ ∑' k, dyPiece f y k := by
  have hr : Tendsto dyR atTop (𝓝[>] 0) :=
    tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n => ‖ballAvg f (dyR n) y‖ₑ) atTop (𝓝 ‖f y‖ₑ) :=
    (continuous_enorm.tendsto _).comp ((tendsto_ballAvg hf y).comp hr)
  exact le_of_tendsto' hlim fun n =>
    (enorm_ballAvg_dyR_le f y n).trans (ENNReal.sum_le_tsum _)

/-- **L6b (weighted Hölder on `ℕ`).** -/
theorem tsum_rpow_three_le (b h : ℕ → ℝ≥0∞) (hh : ∀ k, h k ≠ 0) (hh' : ∀ k, h k ≠ ⊤) :
    (∑' k, b k) ^ (3 : ℝ) ≤
      (∑' k, h k ^ (3 / 2 : ℝ)) ^ (2 : ℝ) * ∑' k, (b k * (h k)⁻¹) ^ (3 : ℝ) := by
  have H := lintegral_mul_rpow_three_le (Measure.count : Measure ℕ)
    (g := fun k => b k * (h k)⁻¹) (h := h) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
  simp only [lintegral_count] at H
  have e : ∀ k, b k * (h k)⁻¹ * h k = b k := fun k => by
    rw [mul_assoc, ENNReal.inv_mul_cancel (hh k) (hh' k), mul_one]
  simp only [e] at H
  exact H

/-- Base functional (product form). -/
def baseFun (f : 𝔼 → ℂ) (y : 𝔼) : ℝ≥0∞ := ∫⁻ a, ballInd 1 a y * ‖f a‖ₑ ^ (3 : ℝ)

theorem volume_closedBall_center (y : 𝔼) (r : ℝ) :
    volume (closedBall y r) = volume (closedBall (0 : 𝔼) r) :=
  Measure.addHaar_closedBall_center _ _ _

theorem dyPiece_zero_rpow_le {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) :
    dyPiece f y 0 ^ (3 : ℝ) ≤ (volume (closedBall (0 : 𝔼) 1))⁻¹ * baseFun f y := by
  have h := enorm_ballAvg_rpow_le hf (r := dyR 0) (dyR_pos 0) y
  simp only [dyR, pow_zero] at h
  rw [volume_closedBall_center, setLIntegral_closedBall_eq] at h
  simpa only [dyPiece, dyR, pow_zero, baseFun] using h

theorem dyPiece_succ_rpow_le {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) (k : ℕ) :
    dyPiece f y (k + 1) ^ (3 : ℝ) ≤
      (volume (closedBall (0 : 𝔼) (dyR k)) * volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
        stepFun f (dyR k) y := by
  have h := enorm_ballAvg_sub_rpow_le hf (dyR_pos (k + 1)) (dyR_succ_le k) y
  rw [volume_closedBall_center y (dyR k), volume_closedBall_center y (dyR (k + 1)),
    setLIntegral_step_eq] at h
  exact h

theorem measurable_stepFun {f : 𝔼 → ℂ} (hf : Continuous f) (r : ℝ) :
    Measurable (stepFun f r) := by
  have h : Measurable (fun q : (𝔼 × 𝔼) × 𝔼 => ballInd r q.1.2 q.1.1 * ballInd r q.2 q.1.1 *
      ‖f q.1.2 - f q.2‖ₑ ^ (3 : ℝ)) :=
    ((Measurable.ballInd' r (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_fst)).mul
      (Measurable.ballInd' r measurable_snd (measurable_fst.comp measurable_fst))).mul
      (Measurable.enormSubRpow hf (measurable_snd.comp measurable_fst) measurable_snd)
  exact h.lintegral_prod_right'.lintegral_prod_right'

theorem measurable_baseFun {f : 𝔼 → ℂ} (hf : Continuous f) : Measurable (baseFun f) := by
  have h : Measurable (fun q : 𝔼 × 𝔼 => ballInd 1 q.2 q.1 * ‖f q.2‖ₑ ^ (3 : ℝ)) :=
    (Measurable.ballInd' 1 measurable_snd measurable_fst).mul
      ((hf.measurable.comp measurable_snd).eNorm.pow_const _)
  exact h.lintegral_prod_right'

/-- **L5 (plane integration of the base).** -/
theorem lintegral_baseFun_plane_le {f : 𝔼 → ℂ} (hf : Continuous f) (P : ℂ →ₗᵢ[ℝ] 𝔼) (x : 𝔼) :
    ∫⁻ w : ℂ, baseFun f (x - P w) ≤ volume (closedBall (0 : ℂ) (2 * 1)) *
      ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) := by
  have hH : Measurable (fun q : ℂ × 𝔼 => ballInd 1 q.2 (x - P q.1) * ‖f q.2‖ₑ ^ (3 : ℝ)) :=
    (Measurable.ballInd' 1 measurable_snd
      (continuous_const.sub (P.continuous.comp continuous_fst)).measurable).mul
      ((hf.measurable.comp measurable_snd).eNorm.pow_const _)
  unfold baseFun
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have hc : volume (closedBall (0 : ℂ) (2 * 1)) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun a => ?_
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
  refine mul_le_mul' ?_ le_rfl
  simp_rw [ballInd_eq_sliceSupp]
  rw [lintegral_indicator_one (measurableSet_sliceSupp _ _ _)]
  exact volume_sliceSupp_le _ _ _

/-- Weights `h_k = (2^{-k})^α`. -/
def dyW (α : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (dyR k ^ α)

theorem dyW_ne_zero (α : ℝ) (k : ℕ) : dyW α k ≠ 0 := by
  unfold dyW; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos (dyR_pos k) _

theorem dyW_ne_top (α : ℝ) (k : ℕ) : dyW α k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The weighted functionals. -/
def dyG (f : 𝔼 → ℂ) : ℕ → 𝔼 → ℝ≥0∞
  | 0 => fun y => (volume (closedBall (0 : 𝔼) 1))⁻¹ * baseFun f y
  | k + 1 => fun y => (volume (closedBall (0 : 𝔼) (dyR k)) *
      volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ * stepFun f (dyR k) y

theorem measurable_dyG {f : 𝔼 → ℂ} (hf : Continuous f) (k : ℕ) : Measurable (dyG f k) := by
  cases k with
  | zero => exact (measurable_baseFun hf).const_mul _
  | succ k => exact (measurable_stepFun hf _).const_mul _

theorem dyPiece_rpow_le {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) (k : ℕ) :
    dyPiece f y k ^ (3 : ℝ) ≤ dyG f k y := by
  cases k with
  | zero => exact dyPiece_zero_rpow_le hf y
  | succ k => exact dyPiece_succ_rpow_le hf y k

/-- **L6c (pointwise).** -/
theorem enorm_rpow_le_tsum_dyG {f : 𝔼 → ℂ} (hf : Continuous f) (α : ℝ) (y : 𝔼) :
    ‖f y‖ₑ ^ (3 : ℝ) ≤ (∑' k, dyW α k ^ (3 / 2 : ℝ)) ^ (2 : ℝ) *
      ∑' k, (dyW α k)⁻¹ ^ (3 : ℝ) * dyG f k y := by
  calc ‖f y‖ₑ ^ (3 : ℝ) ≤ (∑' k, dyPiece f y k) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow (enorm_le_tsum_dyPiece hf y) (by norm_num)
    _ ≤ _ := tsum_rpow_three_le _ _ (dyW_ne_zero α) (dyW_ne_top α)
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
        exact mul_le_mul' le_rfl (dyPiece_rpow_le hf y k)

/-- The step constants. -/
def dyK (α σ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  (dyW α (k + 1))⁻¹ ^ (3 : ℝ) * ((volume (closedBall (0 : 𝔼) (dyR k)) *
      volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
    (volume (closedBall (0 : ℂ) (2 * dyR k)) * ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * σ))))

/-- The kernel double integral. -/
def slobD (σ : ℝ) (f : 𝔼 → ℂ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ)

theorem lintegral_stepFun_plane_le_kernel {f : 𝔼 → ℂ} (hf : Continuous f) (P : ℂ →ₗᵢ[ℝ] 𝔼)
    {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 0 ≤ r) (x : 𝔼) :
    ∫⁻ w : ℂ, stepFun f r (x - P w) ≤ volume (closedBall (0 : ℂ) (2 * r)) *
      (ENNReal.ofReal ((2 * r) ^ (3 + 3 * σ)) * slobD σ f) := by
  refine (lintegral_stepFun_plane_le hf P r x).trans (mul_le_mul' le_rfl ?_)
  rw [slobD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ballInd_mul_le_kernel (by linarith) (by linarith) a b _ ?_
  intro hab; subst hab; simp

/-- **L6d (plane assembly, abstract constants).** -/
theorem lintegral_plane_le_abstract {f : 𝔼 → ℂ} (hf : Continuous f) (P : ℂ →ₗᵢ[ℝ] 𝔼) {α σ : ℝ}
    (hσ : 0 ≤ σ) (x : 𝔼) :
    ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (3 : ℝ) ≤ (∑' k, dyW α k ^ (3 / 2 : ℝ)) ^ (2 : ℝ) *
      ((volume (closedBall (0 : 𝔼) 1))⁻¹ * volume (closedBall (0 : ℂ) (2 * 1)) *
          (∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) + (∑' k, dyK α σ k) * slobD σ f) := by
  set Cw := (∑' k, dyW α k ^ (3 / 2 : ℝ)) ^ (2 : ℝ)
  have hmeas : ∀ k, Measurable fun w : ℂ => (dyW α k)⁻¹ ^ (3 : ℝ) * dyG f k (x - P w) :=
    fun k => ((measurable_dyG hf k).comp
      (continuous_const.sub P.continuous).measurable).const_mul _
  calc ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ w : ℂ, Cw * ∑' k, (dyW α k)⁻¹ ^ (3 : ℝ) * dyG f k (x - P w) :=
        lintegral_mono fun w => enorm_rpow_le_tsum_dyG hf α (x - P w)
    _ = Cw * ∑' k, (dyW α k)⁻¹ ^ (3 : ℝ) * ∫⁻ w : ℂ, dyG f k (x - P w) := by
        rw [lintegral_const_mul _ (Measurable.tsum hmeas), lintegral_tsum
          (fun k => (hmeas k).aemeasurable)]
        congr 1
        refine tsum_congr fun k => ?_
        have hm : Measurable fun w : ℂ => dyG f k (x - P w) :=
          (measurable_dyG hf k).comp (continuous_const.sub P.continuous).measurable
        rw [lintegral_const_mul _ hm]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        have hsplit : (∑' k, (dyW α k)⁻¹ ^ (3 : ℝ) * ∫⁻ w : ℂ, dyG f k (x - P w)) =
            (dyW α 0)⁻¹ ^ (3 : ℝ) * (∫⁻ w : ℂ, dyG f 0 (x - P w)) +
              ∑' k, (dyW α (k + 1))⁻¹ ^ (3 : ℝ) * ∫⁻ w : ℂ, dyG f (k + 1) (x - P w) :=
          tsum_eq_zero_add' CompleteLattice.summable
        rw [hsplit, ← ENNReal.tsum_mul_right]
        have hB : ∑' k, (dyW α (k + 1))⁻¹ ^ (3 : ℝ) * ∫⁻ w : ℂ, dyG f (k + 1) (x - P w) ≤
            ∑' k, dyK α σ k * slobD σ f := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          simp only [dyG, dyK]
          have hm : Measurable fun w : ℂ => stepFun f (dyR k) (x - P w) :=
            (measurable_stepFun hf _).comp (continuous_const.sub P.continuous).measurable
          rw [lintegral_const_mul _ hm]
          calc _ ≤ (dyW α (k + 1))⁻¹ ^ (3 : ℝ) *
                ((volume (closedBall (0 : 𝔼) (dyR k)) *
                  volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
                  (volume (closedBall (0 : ℂ) (2 * dyR k)) *
                    (ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * σ)) * slobD σ f))) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl
                  (lintegral_stepFun_plane_le_kernel hf P hσ (dyR_pos k).le x))
            _ = _ := by ring
        have hA : (dyW α 0)⁻¹ ^ (3 : ℝ) * (∫⁻ w : ℂ, dyG f 0 (x - P w)) ≤
            (volume (closedBall (0 : 𝔼) 1))⁻¹ * volume (closedBall (0 : ℂ) (2 * 1)) *
              ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) := by
          have h0 : dyW α 0 = 1 := by simp [dyW, dyR]
          rw [h0, inv_one, ENNReal.one_rpow, one_mul, dyG]
          have hm : Measurable fun w : ℂ => baseFun f (x - P w) :=
            (measurable_baseFun hf).comp (continuous_const.sub P.continuous).measurable
          rw [lintegral_const_mul _ hm, mul_assoc]
          exact mul_le_mul' le_rfl (lintegral_baseFun_plane_le hf P x)
        exact add_le_add hA hB

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
