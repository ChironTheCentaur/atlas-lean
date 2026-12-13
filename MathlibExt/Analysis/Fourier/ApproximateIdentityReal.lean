/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Approximate identities and Fejér means on `ℝ` in `L¹`

This file proves two results for `L¹(ℝ)`:

* `tendsto_eLpNorm_convolution_rescale_sub`: for `K ∈ L¹(ℝ)` with `∫ K = 1` and
  `K_ε(x) = ε⁻¹ K(x / ε)`, `‖K_ε * f - f‖₁ → 0` as `ε → 0⁺` for every `f ∈ L¹(ℝ)`.
* `tendsto_eLpNorm_sub_fejerMean`: for `f ∈ L¹(ℝ)`, the Fejér means
  `σ_N(x) = (1 / 2π) ∫_{-N}^{N} (1 - |ξ / N|)⁺ f̂(ξ) e^{ixξ} dξ`, where
  `f̂(ξ) = ∫ f(y) e^{-iyξ} dy`, converge to `f` in `L¹(ℝ)` as `N → ∞`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

open MeasureTheory Filter Topology Real
open scoped Convolution ENNReal FourierTransform

section Helpers

/-- Continuity of `L¹` translation distance `a ↦ ∫⁻ x, ‖L (x - a) - L x‖ₑ`
for `L : Lp ℂ 1 volume`. -/
private lemma continuous_lintegral_translate_sub (L : Lp ℂ 1 (volume : Measure ℝ)) :
    Continuous fun a : ℝ => ∫⁻ x : ℝ, ‖L (x - a) - L x‖ₑ := by
  let T : C(ℝ × ℝ, ℝ) := ⟨fun z => z.2 - z.1, continuous_snd.sub continuous_fst⟩
  have hT : ∀ a : ℝ, MeasurePreserving (T.curry a) volume volume :=
    fun a => measurePreserving_sub_right volume a
  let S : ℝ → Lp ℂ 1 (volume : Measure ℝ) :=
    fun a => Lp.compMeasurePreserving (T.curry a) (hT a) L
  have hS : Continuous S :=
    (continuous_const : Continuous fun _ : ℝ => L).compMeasurePreservingLp
      T.curry.continuous hT ENNReal.one_ne_top
  have heq : (fun a : ℝ => ∫⁻ x : ℝ, ‖L (x - a) - L x‖ₑ) = fun a => edist (S a) L := by
    funext a
    rw [Lp.edist_def]
    have hsub : ((S a : ℝ → ℂ) - (L : ℝ → ℂ)) =ᵐ[volume] fun x => L (x - a) - L x := by
      filter_upwards [Lp.coeFn_compMeasurePreserving L (hT a)] with x hx
      change S a x - L x = L (x - a) - L x
      rw [hx]
      rfl
    rw [eLpNorm_congr_ae hsub]
    have hLm : Measurable (L : ℝ → ℂ) := (Lp.stronglyMeasurable L).measurable
    have hmeas : AEStronglyMeasurable (fun x : ℝ => L (x - a) - L x) volume :=
      ((hLm.comp (measurable_id.sub measurable_const)).sub hLm).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  rw [heq]
  exact hS.edist continuous_const

/-- Uniform `L¹` translation bound `∫⁻ x, ‖L (x - a) - L x‖ₑ ≤ 2 * ∫⁻ x, ‖L x‖ₑ`. -/
private lemma lintegral_translate_sub_le (L : Lp ℂ 1 (volume : Measure ℝ)) (a : ℝ) :
    (∫⁻ x : ℝ, ‖L (x - a) - L x‖ₑ) ≤ 2 * ∫⁻ x : ℝ, ‖L x‖ₑ := by
  have hLm : Measurable (L : ℝ → ℂ) := (Lp.stronglyMeasurable L).measurable
  calc
    (∫⁻ x : ℝ, ‖L (x - a) - L x‖ₑ)
        ≤ ∫⁻ x : ℝ, (‖L (x - a)‖ₑ + ‖L x‖ₑ) :=
          lintegral_mono fun x => eNorm_sub_le
    _ = (∫⁻ x : ℝ, ‖L (x - a)‖ₑ) + ∫⁻ x : ℝ, ‖L x‖ₑ :=
          lintegral_add_left' ((hLm.comp (measurable_id.sub measurable_const)).eNorm.aemeasurable) _
    _ = (∫⁻ x : ℝ, ‖L x‖ₑ) + ∫⁻ x : ℝ, ‖L x‖ₑ := by
          rw [lintegral_sub_right_eq_self (fun x => ‖L x‖ₑ) a]
    _ = 2 * ∫⁻ x : ℝ, ‖L x‖ₑ := by
          rw [two_mul]

/-- **Approximate identity in `L¹(ℝ)`** (FourierAnalysis notes, Section 1, Theorem 4). If the
real-valued `K ∈ L¹(ℝ)` has `∫ K = 1` and `K_ε(x) = ε⁻¹ K(x / ε)`, then `‖K_ε * f - f‖₁ → 0` as
`ε → 0⁺` for every complex-valued `f ∈ L¹(ℝ)`. -/
theorem tendsto_eLpNorm_convolution_rescale_sub {K : ℝ → ℝ} (hK : Integrable K)
    (hK_int : ∫ x, K x = 1) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun ε : ℝ => eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume) (𝓝[>] 0) (𝓝 0) := by
  let L : Lp ℂ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hf).toLp f
  have hLf : (L : ℝ → ℂ) =ᵐ[volume] f := (memLp_one_iff_integrable.mpr hf).coeFn_toLp
  have hL_int : Integrable (L : ℝ → ℂ) volume := memLp_one_iff_integrable.mp (Lp.memLp L)
  have hLm : Measurable (L : ℝ → ℂ) := (Lp.stronglyMeasurable L).measurable
  let K₀ : ℝ → ℝ := hK.aestronglyMeasurable.mk K
  have hKK₀ : K =ᵐ[volume] K₀ := hK.aestronglyMeasurable.ae_eq_mk
  have hK₀m : Measurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hK₀_int : Integrable K₀ volume := hK.congr hKK₀
  let Φ : ℝ → ℝ≥0∞ := fun a => ∫⁻ x : ℝ, ‖L (x - a) - L x‖ₑ
  have hΦ_cont : Continuous Φ := continuous_lintegral_translate_sub L
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have hbound : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun x =>
          ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
          1 volume ≤ ∫⁻ y : ℝ, ‖K₀ y‖ₑ * Φ (ε * y) := by
    intro ε hε
    let Kε : ℝ → ℝ := fun y => ε⁻¹ * K (y / ε)
    have hKε_int : Integrable Kε volume := (hK.comp_div hε.ne').const_mul ε⁻¹
    have hKε_one : ∫ y, Kε y = 1 := by
      simp only [Kε, integral_const_mul, Measure.integral_comp_div, abs_of_pos hε, smul_eq_mul,
        hK_int, mul_one, inv_mul_cancel₀ hε.ne']
    have hconv_eq :
        (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) =
          (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) :=
      convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl hLf.symm
    have hae_sub :
        (fun x => (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) =ᵐ[volume]
          fun x => (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) x - L x := by
      rw [hconv_eq]
      filter_upwards [hLf] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae_sub]
    have hsub_meas : AEStronglyMeasurable
        (fun x => (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) x - L x) volume :=
      (hKε_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        hL_int).aestronglyMeasurable.sub hL_int.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hsub_meas]
    have hae_conv : ∀ᵐ x ∂volume,
        (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) x - L x =
          ∫ y : ℝ, K₀ y • (L (x - ε * y) - L x) := by
      filter_upwards [hKε_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hL_int] with
        x hx
      have hint1 : Integrable (fun t => Kε t • L (x - t)) volume := hx
      have hint2 : Integrable (fun t => Kε t • L x) volume := hKε_int.smul_const (L x)
      have h1 : (Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) x - L x =
          ∫ t : ℝ, Kε t • (L (x - t) - L x) := by
        rw [convolution_lsmul]
        have hLx : L x = ∫ t : ℝ, Kε t • L x := by
          rw [integral_smul_const, hKε_one, one_smul]
        conv_lhs => rhs; rw [hLx]
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← smul_sub]
      rw [h1]
      have hch := Measure.integral_comp_mul_left (fun t => Kε t • (L (x - t) - L x)) ε
      have hsimp : (∫ y : ℝ, Kε (ε * y) • (L (x - ε * y) - L x)) =
          ε⁻¹ • ∫ y : ℝ, K y • (L (x - ε * y) - L x) := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Kε, mul_div_cancel_left₀ y hε.ne', mul_smul]
      rw [hsimp, abs_of_pos (inv_pos.mpr hε)] at hch
      have hres : (∫ t : ℝ, Kε t • (L (x - t) - L x)) =
          ∫ y : ℝ, K y • (L (x - ε * y) - L x) := by
        have hmul := congrArg (fun z : ℂ => ε • z) hch.symm
        rw [smul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, one_smul] at hmul
        exact hmul
      rw [hres]
      refine integral_congr_ae ?_
      filter_upwards [hKK₀] with y hy
      rw [hy]
    calc
      (∫⁻ x : ℝ, ‖(Kε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : ℝ → ℂ)) x - L x‖ₑ)
          = ∫⁻ x : ℝ, ‖∫ y : ℝ, K₀ y • (L (x - ε * y) - L x)‖ₑ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae_conv] with x hx
            rw [hx]
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖K₀ y • (L (x - ε * y) - L x)‖ₑ :=
            lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖K₀ y‖ₑ * ‖L (x - ε * y) - L x‖ₑ := by
            refine lintegral_congr fun x => lintegral_congr fun y => eNorm_smul _ _
      _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖K₀ y‖ₑ * ‖L (x - ε * y) - L x‖ₑ := by
            refine lintegral_lintegral_swap ?_
            have hm1 : Measurable fun p : ℝ × ℝ => ‖K₀ p.2‖ₑ :=
              (hK₀m.comp measurable_snd).eNorm
            have hm2 : Measurable fun p : ℝ × ℝ => ‖L (p.1 - ε * p.2) - L p.1‖ₑ :=
              ((hLm.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).sub
                (hLm.comp measurable_fst)).eNorm
            exact (hm1.mul hm2).aemeasurable
      _ = ∫⁻ y : ℝ, ‖K₀ y‖ₑ * Φ (ε * y) := by
            refine lintegral_congr fun y => ?_
            exact lintegral_const_mul'' _
              (((hLm.comp (measurable_id.sub measurable_const)).sub hLm).eNorm.aemeasurable)
  have hlim : Tendsto (fun ε : ℝ => ∫⁻ y : ℝ, ‖K₀ y‖ₑ * Φ (ε * y)) (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ≥0∞ := 2 * ∫⁻ x : ℝ, ‖L x‖ₑ
    have hB_ne_top : B ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) hL_int.hasFiniteIntegral.ne
    have hbound_fin : (∫⁻ y : ℝ, ‖K₀ y‖ₑ * B) ≠ ∞ := by
      rw [lintegral_mul_const' _ _ hB_ne_top]
      exact ENNReal.mul_ne_top hK₀_int.hasFiniteIntegral.ne hB_ne_top
    have hdom := tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε y => ‖K₀ y‖ₑ * Φ (ε * y)) (f := fun _ => 0)
      (bound := fun y => ‖K₀ y‖ₑ * B)
      (Eventually.of_forall fun ε =>
        hK₀m.eNorm.mul (hΦ_cont.measurable.comp (measurable_const.mul measurable_id)))
      (Eventually.of_forall fun ε => Eventually.of_forall fun y =>
        mul_le_mul_right (lintegral_translate_sub_le L (ε * y)) _)
      hbound_fin
      (Eventually.of_forall fun y => by
        have hmul : Tendsto (fun ε : ℝ => ε * y) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa using h0.mul (tendsto_const_nhds (x := y))
        have hΦlim : Tendsto (fun ε : ℝ => Φ (ε * y)) (𝓝[>] 0) (𝓝 0) := by
          have h := hΦ_cont.continuousAt.tendsto.comp hmul
          rw [hΦ_zero] at h
          exact h
        simpa using ENNReal.Tendsto.const_mul hΦlim (Or.inr eNorm_ne_top))
    simpa using hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound ε hε

/-- The continuous-line Fejér kernel `K(t) = (2π)⁻¹ sinc(t / 2)²`. -/
private noncomputable def fejerK (t : ℝ) : ℝ :=
  (2 * π)⁻¹ * Real.sinc (t / 2) ^ 2

private lemma fejerK_nonneg (t : ℝ) : 0 ≤ fejerK t := by
  unfold fejerK
  positivity

private lemma fejerK_integrable : Integrable fejerK volume := by
  have hdom : Integrable (fun t : ℝ => (2 * π)⁻¹ * 2 * (1 + (t / 2) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq.comp_div (by norm_num : (2 : ℝ) ≠ 0)).const_mul _
  have hcont : Continuous fejerK :=
    continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (fejerK_nonneg t)]
  unfold fejerK
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hden_pos : 0 < 1 + (t / 2) ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hden_pos]
  by_cases ht : |t / 2| ≤ 1
  · have hsq1 : Real.sinc (t / 2) ^ 2 ≤ 1 := by
      have h1 : |Real.sinc (t / 2)| ≤ 1 := Real.abs_sinc_le_one (t / 2)
      nlinarith [sq_abs (Real.sinc (t / 2)), abs_nonneg (Real.sinc (t / 2))]
    have hsq2 : (t / 2) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (t / 2), abs_nonneg (t / 2)]
    nlinarith [sq_nonneg (Real.sinc (t / 2))]
  · push Not at ht
    have ht0 : t / 2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at ht
      linarith
    have hsin : Real.sinc (t / 2) ^ 2 * (t / 2) ^ 2 ≤ 1 := by
      rw [Real.sinc_of_ne_zero ht0, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ht0)]
      exact Real.sin_sq_le_one _
    have hsq2 : 1 ≤ (t / 2) ^ 2 := by
      nlinarith [sq_abs (t / 2), abs_nonneg (t / 2)]
    have hsq_nonneg : 0 ≤ Real.sinc (t / 2) ^ 2 := sq_nonneg _
    nlinarith

/-- Tent Fourier integral: `∫_{-1}^1 (1 - |u|) e^{i u s} du = sinc(s / 2)²`. -/
private lemma tent_integral (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * s * Complex.I)) =
      ((Real.sinc (s / 2) ^ 2 : ℝ) : ℂ) := by
  have hcont : Continuous fun u : ℝ =>
      ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * s * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft :
      (∫ u in (-1 : ℝ)..0, ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * s * Complex.I)) =
        ∫ u in (0 : ℝ)..1, ((1 - |u| : ℝ) : ℂ) * Complex.exp (-(u * s * Complex.I)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ => ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * s * Complex.I))
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp [abs_neg, Complex.ofReal_neg, neg_mul]
  have hcont_neg : Continuous fun u : ℝ =>
      ((1 - |u| : ℝ) : ℂ) * Complex.exp (-(u * s * Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).neg))
  rw [hleft, ← intervalIntegral.integral_add (hcont_neg.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 0 1)]
  have hreal_eq :
      (∫ u in (0 : ℝ)..1,
          ((1 - |u| : ℝ) : ℂ) * Complex.exp (-(u * s * Complex.I)) +
            ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * s * Complex.I)) =
        ((∫ u in (0 : ℝ)..1, 2 * ((1 - u) * Real.cos (u * s)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact hu.1
    rw [abs_of_nonneg hu0]
    have hcos : Complex.exp (-(u * s * Complex.I)) + Complex.exp (u * s * Complex.I) =
        ((2 * Real.cos (u * s) : ℝ) : ℂ) := by
      have h1 : Complex.exp (u * s * Complex.I) =
          Complex.cos (u * s) + Complex.sin (u * s) * Complex.I := by
        simpa [Complex.ofReal_mul] using Complex.exp_mul_I (u * s : ℂ)
      have h2 : Complex.exp (-(u * s * Complex.I)) =
          Complex.cos (u * s) - Complex.sin (u * s) * Complex.I := by
        have hneg : -(u * s * Complex.I) = (-(u * s : ℂ)) * Complex.I := by ring
        rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2]
      push_cast
      ring
    calc
      ((1 - u : ℝ) : ℂ) * Complex.exp (-(u * s * Complex.I)) +
          ((1 - u : ℝ) : ℂ) * Complex.exp (u * s * Complex.I)
          = ((1 - u : ℝ) : ℂ) *
              (Complex.exp (-(u * s * Complex.I)) + Complex.exp (u * s * Complex.I)) := by ring
      _ = ((1 - u : ℝ) : ℂ) * ((2 * Real.cos (u * s) : ℝ) : ℂ) := by rw [hcos]
      _ = ((2 * ((1 - u) * Real.cos (u * s)) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal_eq]
  congr 1
  by_cases hs : s = 0
  · subst hs
    simp only [mul_zero, Real.cos_zero, mul_one, zero_div, Real.sinc_zero, one_pow]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 * (1 - u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      convert h1.sub h2 using 1
      ring
    have hci : IntervalIntegrable (fun u : ℝ => 2 * (1 - u)) volume 0 1 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
    norm_num
  · let G : ℝ → ℝ := fun u =>
      2 * ((1 - u) * Real.sin (u * s) / s - Real.cos (u * s) / s ^ 2)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (2 * ((1 - u) * Real.cos (u * s))) u := by
      intro u _
      have hus : HasDerivAt (fun x : ℝ => x * s) s u := by
        simpa using (hasDerivAt_id u).mul_const s
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * s)) (Real.cos (u * s) * s) u :=
        hus.sin
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * s)) (-Real.sin (u * s) * s) u := by
        simpa [neg_mul] using hus.cos
      have h1u : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hprod := (h1u.mul hsin).div_const s
      have hterm2 := hcos.div_const (s ^ 2)
      convert (hprod.sub hterm2).const_mul 2 using 1
      field_simp [hs]
      ring
    have hci : IntervalIntegrable (fun u : ℝ => 2 * ((1 - u) * Real.cos (u * s))) volume 0 1 :=
      (continuous_const.mul
        ((continuous_const.sub continuous_id).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
    have hs2 : s / 2 ≠ 0 := div_ne_zero hs (by norm_num)
    rw [Real.sinc_of_ne_zero hs2]
    have hcos_half : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (x := s / 2)
      simpa [mul_div_cancel₀] using h
    simp only [G, sub_self, zero_mul, zero_div, zero_sub, one_mul, sub_zero, Real.sin_zero,
      Real.cos_zero, hcos_half]
    field_simp [hs]
    ring

/-- The Fejér kernel has unit integral `∫ t, fejerK t = 1`, proved via Fourier inversion on the
tent function `η ↦ (1 - |2π η|)⁺`. -/
private lemma integral_fejerK : ∫ t : ℝ, fejerK t = 1 := by
  let g : ℝ → ℂ := fun η => ((max (1 - |2 * π * η|) 0 : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_abs.comp (continuous_const.mul continuous_id))).max
        continuous_const)
  have hpi : 0 < 2 * π := by positivity
  have hsupp : Function.support g ⊆ Set.Ioc (-(2 * π)⁻¹) (2 * π)⁻¹ := by
    intro η hη
    simp only [Function.mem_support, g, ne_eq, Complex.ofReal_eq_zero] at hη
    have hpos : 0 < 1 - |2 * π * η| := by
      by_contra hle
      push Not at hle
      exact hη (max_eq_right hle)
    rw [abs_mul, abs_of_pos hpi] at hpos
    have habs : |η| < (2 * π)⁻¹ := by
      rw [← mul_lt_mul_iff_right₀ hpi, mul_inv_cancel₀ hpi.ne']
      linarith
    rw [abs_lt] at habs
    exact ⟨habs.1, habs.2.le⟩
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (hsupp.trans Set.Ioc_subset_Icc_self))
  have hFg : ∀ t : ℝ, 𝓕 g t = (fejerK t : ℂ) := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsupp' :
        Function.support (fun η : ℝ => Complex.exp (↑(-2 * π * η * t) * Complex.I) • g η) ⊆
          Set.Ioc (-(2 * π)⁻¹) (2 * π)⁻¹ := by
      intro η hη
      apply hsupp
      intro h0
      apply hη
      simp [h0]
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp']
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => ((max (1 - |u|) 0 : ℝ) : ℂ) * Complex.exp (u * (-t : ℂ) * Complex.I))
      (a := -(2 * π)⁻¹) (b := (2 * π)⁻¹) hpi.ne'
    have hlim_a : 2 * π * -(2 * π)⁻¹ = (-1 : ℝ) := by field_simp [hpi.ne']
    have hlim_b : 2 * π * (2 * π)⁻¹ = (1 : ℝ) := by field_simp [hpi.ne']
    rw [hlim_a, hlim_b] at hch
    have hfun :
        (∫ η in -(2 * π)⁻¹..(2 * π)⁻¹,
            Complex.exp (↑(-2 * π * η * t) * Complex.I) • g η) =
          ∫ η in -(2 * π)⁻¹..(2 * π)⁻¹,
            ((max (1 - |2 * π * η|) 0 : ℝ) : ℂ) *
              Complex.exp (((2 * π * η : ℝ) : ℂ) * (-t : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun η _ => ?_
      dsimp only [g]
      rw [smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    rw [hfun, hch]
    have hmax :
        (∫ u in (-1 : ℝ)..1,
            ((max (1 - |u|) 0 : ℝ) : ℂ) * Complex.exp (u * (-t : ℂ) * Complex.I)) =
          ∫ u in (-1 : ℝ)..1,
            ((1 - |u| : ℝ) : ℂ) * Complex.exp (u * ((-t : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have habs : |u| ≤ 1 := abs_le.mpr hu
      rw [max_eq_left (sub_nonneg.mpr habs), Complex.ofReal_neg]
    rw [hmax, tent_integral (-t)]
    have hsinc : Real.sinc (-t / 2) = Real.sinc (t / 2) := by
      rw [neg_div, Real.sinc_neg]
    rw [hsinc]
    simp only [fejerK, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
  have hFg_eq : 𝓕 g = fun t : ℝ => (fejerK t : ℂ) := funext hFg
  have hFg_int : Integrable (𝓕 g) volume := hFg_eq ▸ fejerK_integrable.ofReal
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (v := (0 : ℝ)) hg_cont.continuousAt
  rw [Real.fourierInv_eq, hFg_eq] at hinv
  have hlhs : (∫ t : ℝ, 𝐞 (inner ℝ t (0 : ℝ)) • (fejerK t : ℂ)) =
      ((∫ t : ℝ, fejerK t : ℝ) : ℂ) := by
    have hsimp : (fun t : ℝ => 𝐞 (inner ℝ t (0 : ℝ)) • (fejerK t : ℂ)) =
        fun t => (fejerK t : ℂ) := by
      funext t
      simp
    rw [hsimp]
    exact Complex.ofRealCLM.integral_comp_comm fejerK_integrable
  have hrhs : g 0 = 1 := by simp [g]
  rw [hlhs, hrhs] at hinv
  exact Complex.ofReal_injective (by simpa using hinv)

/-- For `N > 0`, the Fejér mean `σ_N(x)` equals the rescaled Fejér convolution
`(fejerK_{N⁻¹} ⋆ f) x`. -/
private lemma fejerMean_eq_convolution {f : ℝ → ℂ} (hf : Integrable f volume)
    {N : ℝ} (hN : 0 < N) (x : ℝ) :
    (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I) =
      ((fun y => (N⁻¹)⁻¹ * fejerK (y / N⁻¹)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  let F : ℝ → ℝ → ℂ := fun ξ y =>
    ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * Complex.exp ((x - y) * ξ * Complex.I) * f y
  have hinner : ∀ ξ : ℝ,
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I) =
        ∫ y : ℝ, F ξ y := by
    intro ξ
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [F]
    have hexp : Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I) =
        Complex.exp ((x - y) * ξ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * (Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I)
          = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
              (Complex.exp (-(y * ξ * Complex.I)) * Complex.exp (x * ξ * Complex.I)) * f y := by
            ring
      _ = ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) * Complex.exp ((x - y) * ξ * Complex.I) * f y := by
            rw [hexp]
  simp_rw [hinner]
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (-N) N)).prod volume) := by
    have hcont1 : Continuous fun p : ℝ × ℝ =>
        ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) * Complex.exp ((x - p.2) * p.1 * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_abs.comp (continuous_fst.div_const N))).max
          continuous_const)).mul
        (Complex.continuous_exp.comp
          ((((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)))
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (-N) N)).prod volume) :=
      hcont1.aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hdom_const : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc (-N) N)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖)
        ((volume.restrict (Set.uIoc (-N) N)).prod volume) :=
      hdom_const.mul_prod hf.norm
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmax_nonneg : 0 ≤ max (1 - |p.1 / N|) 0 := le_max_right _ _
    have hmax_le : max (1 - |p.1 / N|) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      linarith [abs_nonneg (p.1 / N)]
    have hexp_norm : ‖Complex.exp (((x : ℂ) - (p.2 : ℂ)) * (p.1 : ℂ) * Complex.I)‖ = 1 := by
      have hcast : ((x : ℂ) - (p.2 : ℂ)) * (p.1 : ℂ) * Complex.I =
          (((x - p.2) * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    rw [abs_of_nonneg hmax_nonneg, hexp_norm, mul_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hmax_le
  rw [intervalIntegral_integral_swap hF_int, ← integral_const_mul, convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [F]
  rw [intervalIntegral.integral_mul_const, ← mul_assoc]
  have hker :
      (1 / (2 * π) : ℂ) *
          ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            Complex.exp ((x - y) * ξ * Complex.I) =
        (((N⁻¹)⁻¹ * fejerK ((x - y) / N⁻¹) : ℝ) : ℂ) := by
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun ξ : ℝ => ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp ((x - y) * ξ * Complex.I))
      (a := (-1 : ℝ)) (b := 1) hN.ne'
    have ha : N * (-1 : ℝ) = -N := by ring
    have hb : N * (1 : ℝ) = N := by ring
    rw [ha, hb] at hch
    have hres :
        (∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            Complex.exp ((x - y) * ξ * Complex.I)) =
          (N : ℂ) * ∫ u in (-1 : ℝ)..1,
            ((1 - |u| : ℝ) : ℂ) * Complex.exp ((u : ℂ) * ((N * (x - y) : ℝ) : ℂ) * Complex.I) := by
      have hmul := congrArg (fun z : ℂ => N • z) hch.symm
      rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul, Complex.real_smul] at hmul
      rw [hmul]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have hdiv : N * u / N = u := mul_div_cancel_left₀ u hN.ne'
      rw [hdiv, max_eq_left (sub_nonneg.mpr (abs_le.mpr hu))]
      congr 2
      push_cast
      ring
    rw [hres, tent_integral (N * (x - y))]
    simp only [fejerK, inv_inv, div_inv_eq_mul, mul_comm (x - y) N]
    push_cast
    ring
  rw [hker, Complex.real_smul]

/-- **Fejér means of the Fourier integral in `L¹(ℝ)`** (FourierAnalysis notes, Section 1,
Theorem 3). For `f ∈ L¹(ℝ)` with `f̂(ξ) = ∫ f(y) e^{-iyξ} dy`, the means
`σ_N(x) = (1/2π) ∫_{-N}^{N} (1 - |ξ/N|)⁺ f̂(ξ) e^{ixξ} dξ` converge to `f` in `L¹` as `N → ∞`. -/
theorem tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  have hconv := (tendsto_eLpNorm_convolution_rescale_sub fejerK_integrable integral_fejerK hf).comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  refine hconv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  let gN : ℝ → ℂ := (fun y => (N⁻¹)⁻¹ * fejerK (y / N⁻¹)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  change eLpNorm (fun x => gN x - f x) 1 volume = _
  rw [show (fun x => gN x - f x) = gN - f from rfl, eLpNorm_sub_comm]
  congr 1
  funext x
  change f x - gN x = f x - _
  rw [fejerMean_eq_convolution hf hN x]

end Helpers

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
