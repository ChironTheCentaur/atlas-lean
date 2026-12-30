/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D`
-/

open MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MeasureTheory Real SchwartzMap
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.boxMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxMode

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_boxMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxMode

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_boxMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxMode

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.realCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realCoef

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.realPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realPhi

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.realIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realIdx

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.abs_realPhi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_realPhi_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_realPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_realPhi

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.sum_realCoef_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_realCoef_mul

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.realCoef_temperate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realCoef_temperate

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.abs_realCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_realCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.fderiv_realCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_realCoef

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.abs_fderiv_realCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_fderiv_realCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.gradAmp_realIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradAmp_realIdx

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.abs_gradAmp_realIdx_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_gradAmp_realIdx_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.sum_realIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_realIdx

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.wNorm_phiWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wNorm_phiWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.ampCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampCoef

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.coefBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coefBound

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_ampCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.fderiv_ampCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_ampCoef

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.differentiable_ampCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_ampCoef

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_fderiv_ampCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_ampCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_sum_fderiv_ampCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sum_fderiv_ampCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.sum_coefBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_coefBound_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.unifConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unifConst

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.sqrt_le_sqrt_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_le_sqrt_of_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.truncSymL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncSymL2

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_inner_truncSymL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_truncSymL2_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.ampOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampOp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.adjAmpOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjAmpOp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.ampForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampForm

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.exists_norm_le_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_le_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.integrable_weight_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_weight_mul

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_anisoDir_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_anisoDir_p

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_shift

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.factOp_eq_ampOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factOp_eq_ampOp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.factAdj_eq_adjAmpOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factAdj_eq_adjAmpOp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.ae_mem_Ioc_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_mem_Ioc_param

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.ae_tendsto_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_amp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.tendsto_integral_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_amp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_amp_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_amp_integrand

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_amp_integrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_amp_integrand_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_integral_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_integral_amp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_integral_amp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_amp_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_shift2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_shift2

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.tendsto_integral_conj_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_conj_amp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.realAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realAmp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.continuous_realAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_realAmp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.abs_realAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_realAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.tendsto_realAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_realAmp

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.inner_truncSymL2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_truncSymL2_eq

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.norm_ampForm_le_halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampForm_le_halfSobolev

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.hasSum_ampCoef_of_boxSmooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_ampCoef_of_boxSmooth

/--
info: 'MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.boxCoeff_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxCoeff_const_mul

/-! ### Controls -/

namespace Ctl

/-- `cos θ cos s` has the box regularity for `P = π` (as in #1563's twin). -/
noncomputable def cc : BoxSmooth π fun θ s => ((Real.cos θ * Real.cos s : ℝ) : ℂ) where
  gt θ s := ((-Real.sin θ * Real.cos s : ℝ) : ℂ)
  gtt θ s := ((-Real.cos θ * Real.cos s : ℝ) : ℂ)
  gs θ s := ((Real.cos θ * -Real.sin s : ℝ) : ℂ)
  gss θ s := ((Real.cos θ * -Real.cos s : ℝ) : ℂ)
  gtts θ s := ((-Real.cos θ * -Real.sin s : ℝ) : ℂ)
  gttss θ s := ((-Real.cos θ * -Real.cos s : ℝ) : ℂ)
  hgt θ s := ((Real.hasDerivAt_cos θ).mul_const (Real.cos s)).ofReal_comp
  hgtt θ s := ((Real.hasDerivAt_sin θ).neg.mul_const (Real.cos s)).ofReal_comp
  hgs θ s := ((Real.hasDerivAt_cos s).const_mul (Real.cos θ)).ofReal_comp
  hgss θ s := ((Real.hasDerivAt_sin s).neg.const_mul (Real.cos θ)).ofReal_comp
  hgtts θ s := ((Real.hasDerivAt_cos s).const_mul (-Real.cos θ)).ofReal_comp
  hgttss θ s := ((Real.hasDerivAt_sin s).neg.const_mul (-Real.cos θ)).ofReal_comp
  cont := by fun_prop
  cont_tt := by fun_prop
  cont_ss := by fun_prop
  cont_ttss := by fun_prop
  per_t s := by simp
  per_tt s := by simp
  per_s θ := by simp
  per_ss θ := by simp
  per_tts θ := by simp
  per_ttss θ := by simp

theorem norm_cc_le (x y : ℝ) : ‖((Real.cos x * Real.cos y : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  nlinarith [abs_cos_le_one x, abs_cos_le_one y, abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

theorem norm_cc_gss (θ s : ℝ) : ‖cc.gss θ s‖ ≤ 1 := by
  simp only [cc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
  nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]

theorem norm_cc_gtt (θ s : ℝ) : ‖cc.gtt θ s‖ ≤ 1 := by
  simp only [cc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
  nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]

theorem norm_cc_gttss (θ s : ℝ) : ‖cc.gttss θ s‖ ≤ 1 := by
  simp only [cc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
  nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]

/-- The centre `(3, 0, 0)` of the bump. -/
noncomputable def c₀ : E3 := EuclideanSpace.single 0 3

theorem norm_c₀ : ‖c₀‖ = 3 := by simp [c₀]

/-- A smooth bump `g` with `g = 1` on `B(c₀, 1)` and `g = 0` off `B(c₀, 2)`. -/
noncomputable def bump : ContDiffBump c₀ := ⟨1, 2, one_pos, one_lt_two⟩

/-- The control amplitude `b(z, θ, s) = g(z) cos θ cos s`. -/
noncomputable def bC (z : E3) (θ s : ℝ) : ℂ := (bump z : ℂ) * ((Real.cos θ * Real.cos s : ℝ) : ℂ)

/-- Its `z`-derivative `v ↦ (∂ᵥ g)(z) cos θ cos s`. -/
noncomputable def dbC (z : E3) (θ s : ℝ) : E3 →L[ℝ] ℂ :=
  ((Real.cos θ * Real.cos s : ℝ) : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ bump z))

theorem dbC_apply (z : E3) (θ s : ℝ) (v : E3) :
    dbC z θ s v = ((Real.cos θ * Real.cos s : ℝ) : ℂ) * (fderiv ℝ bump z v : ℂ) := rfl

theorem bump_zero : bump (0 : E3) = 0 :=
  bump.zero_of_le_dist (by simp [bump, dist_comm, dist_zero_right, norm_c₀]; norm_num)

theorem bump_eq_zero {z : E3} (hz : 5 < ‖z - 0‖) : bump z = 0 := by
  refine bump.zero_of_le_dist ?_
  simp only [bump, sub_zero] at hz ⊢
  have := norm_sub_norm_le z c₀
  rw [dist_eq_norm, norm_c₀] at *
  linarith

theorem exists_fderiv_bound : ∃ C, ∀ z, ‖fderiv ℝ bump z‖ ≤ C :=
  ((bump.contDiff (n := 1)).continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (bump.hasCompactSupport.fderiv (𝕜 := ℝ))

theorem ampC1_ctl {C : ℝ} (hC : ∀ z, ‖fderiv ℝ bump z‖ ≤ C) : AmpC1 bC dbC C where
  hasFDeriv z θ s := by
    have hg : HasFDerivAt (fun z => (bump z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ bump z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((bump.contDiff (n := 1)).differentiable (by norm_num) z).hasFDerivAt
    refine (hg.mul_const ((Real.cos θ * Real.cos s : ℝ) : ℂ)).congr_fderiv ?_
    ext v
    simp [dbC]
  cont z := by unfold bC; fun_prop
  cont_d z := by
    unfold dbC
    exact (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => Real.cos q.1 * Real.cos q.2)).smul
      continuous_const
  bound z θ s := by
    unfold dbC
    refine (norm_smul_le (((Real.cos θ * Real.cos s : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ bump z) : E3 →L[ℝ] ℂ)).trans ?_
    refine (mul_le_mul (norm_cc_le θ s) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul, Complex.ofRealCLM_norm, one_mul]
    exact hC z

theorem norm_mul_le' {C : ℝ} (hC : ∀ z, ‖fderiv ℝ bump z‖ ≤ C) (z v : E3) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u * (fderiv ℝ bump z v : ℂ)‖ ≤ C * ‖v‖ := by
  rw [norm_mul, Complex.norm_real]
  calc ‖u‖ * ‖fderiv ℝ bump z v‖ ≤ 1 * (‖fderiv ℝ bump z‖ * ‖v‖) :=
        mul_le_mul hu ((fderiv ℝ bump z).le_opNorm v) (norm_nonneg _) zero_le_one
    _ ≤ C * ‖v‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg v)

/-- `(θ, s) ↦ ∂ᵥ b(z, θ, s)` has the box regularity, with derivatives `≤ C ‖v‖`. -/
noncomputable def ampDeriv_ctl {C : ℝ} (hC : ∀ z, ‖fderiv ℝ bump z‖ ≤ C) :
    AmpDerivSmooth π dbC C where
  sm z v :=
    { gt := fun θ s => cc.gt θ s * (fderiv ℝ bump z v : ℂ)
      gtt := fun θ s => cc.gtt θ s * (fderiv ℝ bump z v : ℂ)
      gs := fun θ s => cc.gs θ s * (fderiv ℝ bump z v : ℂ)
      gss := fun θ s => cc.gss θ s * (fderiv ℝ bump z v : ℂ)
      gtts := fun θ s => cc.gtts θ s * (fderiv ℝ bump z v : ℂ)
      gttss := fun θ s => cc.gttss θ s * (fderiv ℝ bump z v : ℂ)
      hgt := fun θ s => by simp only [dbC_apply]; exact (cc.hgt θ s).mul_const _
      hgtt := fun θ s => (cc.hgtt θ s).mul_const _
      hgs := fun θ s => by simp only [dbC_apply]; exact (cc.hgs θ s).mul_const _
      hgss := fun θ s => (cc.hgss θ s).mul_const _
      hgtts := fun θ s => (cc.hgtts θ s).mul_const _
      hgttss := fun θ s => (cc.hgttss θ s).mul_const _
      cont := by simp only [dbC_apply]; exact cc.cont.mul continuous_const
      cont_tt := cc.cont_tt.mul continuous_const
      cont_ss := cc.cont_ss.mul continuous_const
      cont_ttss := cc.cont_ttss.mul continuous_const
      per_t := fun s => by simp only [dbC_apply]; rw [cc.per_t]
      per_tt := fun s => by rw [cc.per_tt]
      per_s := fun θ => by simp only [dbC_apply]; rw [cc.per_s]
      per_ss := fun θ => by rw [cc.per_ss]
      per_tts := fun θ => by rw [cc.per_tts]
      per_ttss := fun θ => by rw [cc.per_ttss] }
  hss z v θ s := norm_mul_le' hC z v (norm_cc_gss θ s)
  htt z v θ s := norm_mul_le' hC z v (norm_cc_gtt θ s)
  httss z v θ s := norm_mul_le' hC z v (norm_cc_gttss θ s)

theorem ampCoef_ctl (q : ℤ × ℤ) :
    ampCoef pi_pos bC q = fun z => (bump z : ℂ) *
      boxCoeff pi_pos (fun θ s => ((Real.cos θ * Real.cos s : ℝ) : ℂ)) q.1 q.2 := by
  funext z
  exact boxCoeff_const_mul pi_pos _ _ _ _

theorem hcT_ctl (q : ℤ × ℤ) : (ampCoef pi_pos bC q).HasTemperateGrowth := by
  rw [ampCoef_ctl]
  refine HasCompactSupport.hasTemperateGrowth ?_ ?_
  · exact (bump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  · exact (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul contDiff_const

theorem hconv_ctl (x : E3) (θ s : ℝ) (hθ : θ ∈ Set.Ioc 0 (2 * π)) (hs : s ∈ Set.Ioc (-π) π) :
    HasSum (fun q => ampCoef pi_pos bC q x * boxMode π q θ s) (bC x θ s) := by
  refine hasSum_ampCoef_of_boxSmooth pi_pos (fun z => cc.const_mul (bump z : ℂ))
    (fun z => ⟨‖(bump z : ℂ)‖, fun θ s => ?_, fun θ s => ?_, fun θ s => ?_, fun θ s => ?_⟩)
    x θ s hθ hs
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_le θ s)
  · show ‖(bump z : ℂ) * cc.gss θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gss θ s)
  · show ‖(bump z : ℂ) * cc.gtt θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gtt θ s)
  · show ‖(bump z : ℂ) * cc.gttss θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gttss θ s)

theorem anisoAdm_ctl :
    AnisoAdm 1 1 3 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos) :=
  anisoAdm_gaussCutoff one_pos (by fun_prop) one_pos
    (fun θ => by linarith [Real.neg_one_le_cos θ]) (fun θ => by linarith [Real.cos_le_one θ])
    one_pos

theorem hχ_ctl (s : ℝ) (hs : π ≤ |s|) : gaussCutoff (S := 1) one_pos s = 0 :=
  gaussCutoff_eq_zero one_pos (by linarith [Real.pi_gt_three])

/-- **Non-vacuity.** Every hypothesis of the headline holds for `b(z, θ, s) = g(z) cos θ cos s`
with a smooth bump `g` vanishing at `z₀ = 0` and off `‖z‖ ≤ 5`, and `Re b ≠ 0` at `(c₀, 0, 0)`. -/
theorem headline_nonvacuous (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) :
    (bC c₀ 0 0).re ≠ 0 ∧ ∃ C, ∀ f : 𝓢(E3, ℂ),
      ‖ampForm A 1 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos)
          (fun x θ s => (bC x θ s).re) f‖ ≤
        unifConst 1 1 3 a₀ π C 5 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos) *
          ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight 1 ξ := by
  refine ⟨?_, ?_⟩
  · have : bump c₀ = 1 := bump.one_of_mem_closedBall (by simp [bump])
    simp [bC, this]
  obtain ⟨C, hC⟩ := exists_fderiv_bound
  refine ⟨C, fun f => ?_⟩
  exact norm_ampForm_le_halfSobolev pi_pos anisoAdm_ctl (ampC1_ctl hC) (ampDeriv_ctl hC)
    (z₀ := 0) (fun θ s => by simp [bC, bump_zero]) (by norm_num)
    (fun z hz θ s => by simp [bC, bump_eq_zero hz]) hcT_ctl A hχ_ctl hconv_ctl ha₀ hA f

end Ctl
/--
info: '_private.MathlibExtTest.Analysis.Scattering.SeriesAngularLimitL2Absorption3D.0.Ctl.headline_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ctl.headline_nonvacuous
