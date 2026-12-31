/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D`

* Axiom guards for every declaration of the module.
* `rateKernel_yukawa`: the Yukawa kernel `e^{-|x-y|} / |x-y|` is a `RateKernel` of rate `1/2`.
* `halfNorm_indicator_pos`: its form at the indicator of a ball is positive, so by
  `exists_rate_form_bound` the `H^{-1/2}` norm of the indicator is positive.
-/

namespace MathlibExtTest.Analysis.Scattering.DecayKernelHalfSobolev3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.DecayKernel.swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DecayKernel.swap

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cut

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.contDiff_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cut

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.cut_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.cut_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.cut_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cut_mem

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.deriv_cut_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_cut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_deriv_cut_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_deriv_cut_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rad

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.rad_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rad_pos

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.contDiffAt_rad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_rad

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_fderiv_rad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_rad_le

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.radial_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_mul

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.nearAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearAmp

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.nearAmp_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearAmp_swap

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.offDiag_nearAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiag_nearAmp

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.farKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farKer

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.farKer_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farKer_swap

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.farKer_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farKer_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.integrable_exp_neg_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_exp_neg_norm

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.smooth_farKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smooth_farKer

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.split_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms split_eq

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.ae_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ne

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.form_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms form_split

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_le_of_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_parts

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_half_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_half_add_le

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_half_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_half_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.symm_half_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_half_add

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.symm_half_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_half_sub

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.four_mul_inner_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_mul_inner_map

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_inner_map_le_of_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_map_le_of_quad

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.norm_inner_le_of_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_of_transpose

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_schwartz_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_schwartz_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.invHalf_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invHalf_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.measurable_invHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_invHalf

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.halfForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfForm_eq

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.continuous_halfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_halfForm

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_L2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_L2_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.halfForm_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfForm_add_le

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_form_op' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_form_op

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_L2_bilin_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_L2_bilin_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.halfNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfNorm

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_real_form_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_real_form_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.RateKernel.dilate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RateKernel.dilate

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.halfNorm_dilate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfNorm_dilate

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.exists_rate_form_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_rate_form_bound

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.DecayKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DecayKernel

/--
info: 'MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D.RateKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RateKernel

/-! ## Controls -/

/-- The Yukawa kernel. -/
noncomputable def yukawa (p : E3 × E3) : ℝ := rexp (-rad p) * (rad p)⁻¹

theorem half_le (t : ℝ) : rexp (-t) * (1 + t) ≤ 2 * rexp (-(1 / 2 * t)) := by
  have h := Real.add_one_le_exp (1 / 2 * t)
  have e : rexp (-(1 / 2 * t)) = rexp (-t) * rexp (1 / 2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  nlinarith [Real.exp_pos (-t)]

theorem rateKernel_yukawa : RateKernel (1 / 2) yukawa 4 where
  A_nonneg := by norm_num
  smooth p hp := by
    have := contDiffAt_rad hp
    exact (this.neg.exp).mul (this.inv (rad_pos hp).ne')
  le p hp := by
    have hr := rad_pos hp
    change |rexp (-rad p) * (rad p)⁻¹| ≤ 4 * rexp (-(1 / 2 * rad p)) * (rad p)⁻¹
    rw [abs_of_pos (by positivity)]
    have : rexp (-rad p) ≤ rexp (-(1 / 2 * rad p)) := Real.exp_le_exp.2 (by linarith)
    gcongr
    linarith [Real.exp_pos (-(1 / 2 * rad p))]
  le' p hp := by
    have hr := rad_pos hp
    change _ ≤ 4 * rexp (-(1 / 2 * rad p)) * (rad p ^ 2)⁻¹
    have hd := ((contDiffAt_rad hp).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasDerivAt (fun t => rexp (-t) * t⁻¹) (-(rexp (-rad p) * (1 + rad p) *
        (rad p ^ 2)⁻¹)) (rad p) := by
      refine (((hasDerivAt_id _).neg.exp).mul (hasDerivAt_inv hr.ne')).congr_deriv ?_
      simp only [Pi.neg_apply]
      field_simp
      ring
    have h2 : fderiv ℝ yukawa p = _ := (h1.comp_hasFDerivAt p hd).fderiv
    rw [h2, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * rexp (-(1 / 2 * rad p)) * (rad p ^ 2)⁻¹) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (half_le _) (by positivity))
            (norm_fderiv_rad_le p) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The indicator of the unit ball. -/
noncomputable def ind : E3 → ℝ := (Metric.ball (0 : E3) 1).indicator 1

theorem integrable_ind : Integrable ind :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)

theorem memLp_ind : MemLp ind 2 :=
  memLp_indicator_const (μ := (volume : Measure E3)) 2
    measurableSet_ball.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)

theorem halfNorm_indicator_pos {lam : ℝ} (hlam : 0 < lam) : 0 < halfNorm lam ind := by
  obtain ⟨C, hC, hS⟩ := exists_rate_form_bound hlam (c := 1 / 2) (by norm_num)
  obtain ⟨hi, hb⟩ := hS _ _ rateKernel_yukawa ind ind integrable_ind memLp_ind integrable_ind
    memLp_ind
  have h0 : 0 ≤ fun p : E3 × E3 => yukawa p * (ind p.1 * ind p.2) := fun p => by
    have : ∀ x, 0 ≤ ind x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    have h1 : 0 ≤ rad p := norm_nonneg _
    have := this p.1
    have := (show ∀ x, 0 ≤ ind x from fun x => indicator_nonneg (fun _ _ => zero_le_one) x) p.2
    unfold yukawa
    positivity
  have hpos : 0 < ∫ p : E3 × E3, yukawa p * (ind p.1 * ind p.2) := by
    rw [integral_pos_iff_support_of_nonneg h0 hi]
    set U : Set (E3 × E3) := {p | p.1 ≠ p.2} ∩ Metric.ball (0 : E3) 1 ×ˢ Metric.ball (0 : E3) 1
    have hU : IsOpen U := (isOpen_ne_fun continuous_fst continuous_snd).inter
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hne : U.Nonempty := by
      refine ⟨(0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1), ?_, by simp, ?_⟩
      · intro h
        have := congrArg norm h
        norm_num [norm_smul] at this
      · rw [mem_ball_zero_iff, norm_smul]; norm_num
    have : (volume : Measure (E3 × E3)).IsOpenPosMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    refine (hU.measure_pos _ hne).trans_le (measure_mono fun p hp => ?_)
    have hr := rad_pos hp.1
    have h1 : ind p.1 = 1 := indicator_of_mem hp.2.1 _
    have h2 : ind p.2 = 1 := indicator_of_mem hp.2.2 _
    rw [Function.mem_support, h1, h2, yukawa]
    positivity
  rw [abs_of_pos hpos] at hb
  have := hpos.trans_le hb
  by_contra h
  have h' : halfNorm lam ind ≤ 0 := not_lt.1 h
  nlinarith

end MathlibExtTest.Analysis.Scattering.DecayKernelHalfSobolev3D
