/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D`

Axiom guards for every theorem, and a non-vacuity instance of the headline: a nonzero symmetric
matrix amplitude (every entry the control amplitude of #1583's twin, `δ · bump(z) cos θ cos s`),
the identity frame, zero remainder, `λ = 1`.
-/

open MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D
open MathlibExt.Analysis.Scattering.LocalBoxCurvedCoercivityAssembly3D
open MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D
open MeasureTheory Real SchwartzMap
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.measurable_amp_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_amp_integrand

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.norm_ampIntegrand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampIntegrand_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.integrable_amp_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_amp_integrand

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.ampOp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampOp_add

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.norm_ampOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampOp_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.stronglyMeasurable_ampOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_ampOp

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.integrable_conj_mul_ampOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conj_mul_ampOp

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.crossForm_add_crossForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossForm_add_crossForm

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.halfNorm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfNorm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.fourier_add_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_add_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.integrable_div_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_div_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.halfNorm_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfNorm_add_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.AngAmp.measurable_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AngAmp.measurable_re

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.AngAmp.abs_re_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AngAmp.abs_re_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.AngAmp.abs_quadForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AngAmp.abs_quadForm_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.abs_angForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_angForm_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.frozenForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozenForm_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.norm_sum_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sum_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.vecBoxForm_coercive_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecBoxForm_coercive_of

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.exists_vec_box_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_vec_box_coercive

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.vecSchwartz_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecSchwartz_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.vecSchwartz_sc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecSchwartz_sc

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.sc_vecSchwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sc_vecSchwartz

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.fourier_sc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sc

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.integral_vec_div_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_vec_div_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.abs_opForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_opForm_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.vecBoxForm_coercive_op' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecBoxForm_coercive_op

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.opForm_vecSchwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opForm_vecSchwartz

/--
info: 'MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D.vecBoxForm_coercive_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecBoxForm_coercive_kernel

/-! ### Controls

The amplitude below is copied from #1583's twin (`LocalBoxCurvedCoercivityAssembly3D`). -/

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

/-- A smooth bump with `= 1` on `B(c₀, 1)` and `= 0` off `B(c₀, 2)`. -/
noncomputable def bump : ContDiffBump c₀ := ⟨1, 2, one_pos, one_lt_two⟩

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

/-- The scaled bump `g_δ = δ · bump`. -/
noncomputable def gδ (δ : ℝ) (z : E3) : ℝ := δ * bump z

theorem contDiff_gδ (δ : ℝ) : ContDiff ℝ ∞ (gδ δ) := contDiff_const.mul bump.contDiff

theorem fderiv_gδ (δ : ℝ) (z : E3) : fderiv ℝ (gδ δ) z = δ • fderiv ℝ bump z :=
  fderiv_const_mul ((bump.contDiff (n := 1)).differentiable (by norm_num) z) δ

theorem norm_fderiv_gδ_le {δ C : ℝ} (hδ : 0 ≤ δ) (hC : ∀ z, ‖fderiv ℝ bump z‖ ≤ C) (z : E3) :
    ‖fderiv ℝ (gδ δ) z‖ ≤ δ * C := by
  rw [fderiv_gδ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (hC z) hδ

/-- The control amplitude `b(z, θ, s) = g_δ(z) cos θ cos s`. -/
noncomputable def bC (δ : ℝ) (z : E3) (θ s : ℝ) : ℂ :=
  (gδ δ z : ℂ) * ((Real.cos θ * Real.cos s : ℝ) : ℂ)

/-- Its `z`-derivative. -/
noncomputable def dbC (δ : ℝ) (z : E3) (θ s : ℝ) : E3 →L[ℝ] ℂ :=
  ((Real.cos θ * Real.cos s : ℝ) : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (gδ δ) z))

theorem dbC_apply (δ : ℝ) (z : E3) (θ s : ℝ) (v : E3) :
    dbC δ z θ s v = ((Real.cos θ * Real.cos s : ℝ) : ℂ) * (fderiv ℝ (gδ δ) z v : ℂ) := rfl

theorem ampC1_ctl {δ C : ℝ} (hC : ∀ z, ‖fderiv ℝ (gδ δ) z‖ ≤ C) : AmpC1 (bC δ) (dbC δ) C where
  hasFDeriv z θ s := by
    have hg : HasFDerivAt (fun z => (gδ δ z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (gδ δ) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        (((contDiff_gδ δ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
          (by norm_num) z).hasFDerivAt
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
      (Complex.ofRealCLM.comp (fderiv ℝ (gδ δ) z) : E3 →L[ℝ] ℂ)).trans ?_
    refine (mul_le_mul (norm_cc_le θ s) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul, Complex.ofRealCLM_norm, one_mul]
    exact hC z

theorem norm_mul_le' {δ C : ℝ} (hC : ∀ z, ‖fderiv ℝ (gδ δ) z‖ ≤ C) (z v : E3) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : ‖u * (fderiv ℝ (gδ δ) z v : ℂ)‖ ≤ C * ‖v‖ := by
  rw [norm_mul, Complex.norm_real]
  calc ‖u‖ * ‖fderiv ℝ (gδ δ) z v‖ ≤ 1 * (‖fderiv ℝ (gδ δ) z‖ * ‖v‖) :=
        mul_le_mul hu ((fderiv ℝ (gδ δ) z).le_opNorm v) (norm_nonneg _) zero_le_one
    _ ≤ C * ‖v‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg v)

/-- `(θ, s) ↦ ∂ᵥ b(z, θ, s)` has the box regularity, with derivatives `≤ C ‖v‖`. -/
noncomputable def ampDeriv_ctl {δ C : ℝ} (hC : ∀ z, ‖fderiv ℝ (gδ δ) z‖ ≤ C) :
    AmpDerivSmooth π (dbC δ) C where
  sm z v :=
    { gt := fun θ s => cc.gt θ s * (fderiv ℝ (gδ δ) z v : ℂ)
      gtt := fun θ s => cc.gtt θ s * (fderiv ℝ (gδ δ) z v : ℂ)
      gs := fun θ s => cc.gs θ s * (fderiv ℝ (gδ δ) z v : ℂ)
      gss := fun θ s => cc.gss θ s * (fderiv ℝ (gδ δ) z v : ℂ)
      gtts := fun θ s => cc.gtts θ s * (fderiv ℝ (gδ δ) z v : ℂ)
      gttss := fun θ s => cc.gttss θ s * (fderiv ℝ (gδ δ) z v : ℂ)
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

theorem hcT_ctl (δ : ℝ) (q : ℤ × ℤ) : (ampCoef pi_pos (bC δ) q).HasTemperateGrowth := by
  have e : ampCoef pi_pos (bC δ) q = fun z => (gδ δ z : ℂ) *
      boxCoeff pi_pos (fun θ s => ((Real.cos θ * Real.cos s : ℝ) : ℂ)) q.1 q.2 := by
    funext z; exact boxCoeff_const_mul pi_pos _ _ _ _
  rw [e]
  refine HasCompactSupport.hasTemperateGrowth ?_ ?_
  · have hg : HasCompactSupport (gδ δ) := by unfold gδ; exact bump.hasCompactSupport.mul_left
    exact (hg.comp_left Complex.ofReal_zero).mul_right
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_gδ δ)).mul contDiff_const

theorem hconv_ctl (δ : ℝ) (x : E3) (θ s : ℝ) (hθ : θ ∈ Set.Ioc 0 (2 * π))
    (hs : s ∈ Set.Ioc (-π) π) :
    HasSum (fun q => ampCoef pi_pos (bC δ) q x * boxMode π q θ s) (bC δ x θ s) := by
  refine hasSum_ampCoef_of_boxSmooth pi_pos (fun z => cc.const_mul (gδ δ z : ℂ))
    (fun z => ⟨‖(gδ δ z : ℂ)‖, fun θ s => ?_, fun θ s => ?_, fun θ s => ?_, fun θ s => ?_⟩)
    x θ s hθ hs
  · show ‖(gδ δ z : ℂ) * ((Real.cos θ * Real.cos s : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_le θ s)
  · show ‖(gδ δ z : ℂ) * cc.gss θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gss θ s)
  · show ‖(gδ δ z : ℂ) * cc.gtt θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gtt θ s)
  · show ‖(gδ δ z : ℂ) * cc.gttss θ s‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_cc_gttss θ s)

theorem anisoAdm_ctl :
    AnisoAdm 1 1 3 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos) :=
  anisoAdm_gaussCutoff one_pos (by fun_prop) one_pos
    (fun θ => by linarith [Real.neg_one_le_cos θ]) (fun θ => by linarith [Real.cos_le_one θ])
    one_pos

theorem hχ_ctl (s : ℝ) (hs : π ≤ |s|) : gaussCutoff (S := 1) one_pos s = 0 :=
  gaussCutoff_eq_zero one_pos (by linarith [Real.pi_gt_three])

theorem det_one_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp

/-- **Non-vacuity.** Every entry of the symmetric matrix amplitude is the nonzero control
amplitude `b = δ · bump(z) cos θ cos s` (`δ > 0` explicit from the constants); with the identity
frame `A' = 1`, zero remainder and `λ = 1`, the smallness condition
`9 · unifConst ≤ (c/2) √min(λ, π²)` holds and the headline gives vector single-box coercivity, in `H^{-1/2}` and `H¹`-dual. -/
theorem headline_nonvacuous (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ δ > 0, (bC δ c₀ 0 0).re ≠ 0 ∧ ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ u : Fin 3 → 𝓢(E3, ℂ),
        gaussConst α₀ / 2 / √(1 + frobSq 1) / 2 *
            ∑ i, ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
          vecBoxForm α ψ 1 1 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos) A
            (fun _ _ x θ s => (bC δ x θ s).re) (fun _ => 0) u ∧
        ∀ φ : Fin 3 → 𝓢(E3, ℂ), gaussConst α₀ / 2 / √(1 + frobSq 1) / 2 *
            ‖∑ i, ∫ x, conj (φ i x) * u i x‖ ^ 2 ≤
          (∑ i, ((∫ x, ‖φ i x‖ ^ 2) + ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2)) *
            vecBoxForm α ψ 1 1 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos) A
              (fun _ _ x θ s => (bC δ x θ s).re) (fun _ => 0) u := by
  obtain ⟨C, hC⟩ := exists_fderiv_bound
  set U := unifConst 1 1 3 a₀ π C 5 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 1) one_pos)
  set T := gaussConst α₀ / 2 / √(1 + frobSq 1) / 2 * weightRatio 1
  have hU : 0 ≤ U := unifConst_nonneg _ _ _ _ _ _ _ _ _
  have hF : 0 ≤ frobSq (1 : Matrix (Fin 2) (Fin 2) ℝ) := by unfold frobSq; positivity
  have hT : 0 < T := mul_pos (div_pos (div_pos (half_pos (gaussConst_pos hα₀))
    (Real.sqrt_pos.2 (by linarith))) two_pos) (weightRatio_pos one_pos)
  have hδp : 0 < T / (9 * U + 1) := div_pos hT (by linarith)
  refine ⟨T / (9 * U + 1), hδp, ?_, ?_⟩
  · have : bump c₀ = 1 := bump.one_of_mem_closedBall (by simp [bump])
    rw [bC, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [gδ, this, Real.cos_zero, mul_one]; exact hδp.ne'
  have hδ : 0 ≤ T / (9 * U + 1) := hδp.le
  have hC' := norm_fderiv_gδ_le hδ hC
  have hb : ∀ i j : Fin 3, AngAmp pi_pos (T / (9 * U + 1) * C) 5 0 (bC (T / (9 * U + 1))) :=
    fun _ _ => ⟨⟨_, ampC1_ctl hC', ⟨ampDeriv_ctl hC'⟩⟩, fun θ s => by simp [bC, gδ, bump_zero],
      fun z hz θ s => by simp [bC, gδ, bump_eq_zero hz], hcT_ctl _, hconv_ctl _⟩
  obtain ⟨S₀, hS₀⟩ := exists_vec_box_coercive A anisoAdm_ctl (by norm_num : (0 : ℝ) ≤ 5)
    hχ_ctl ha₀ hA (b := fun _ _ => bC (T / (9 * U + 1))) hb (fun _ _ => rfl) hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, -, -, -, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, fun α hα u => ?_⟩
  have hsmall : 9 * unifConst 1 1 3 a₀ π (T / (9 * U + 1) * C) 5 (fun θ => 2 + Real.cos θ)
      (gaussCutoff (S := 1) one_pos) + 0 ≤ T := by
    rw [add_zero, unifConst_mul hδ]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  exact h5 α hα 1 det_one_ne (fun _ => 0) 0 (fun u => by simp) le_rfl hsmall u

end Ctl

/--
info: '_private.MathlibExtTest.Analysis.Scattering.CurvedVectorBoxCoercivity3D.0.Ctl.headline_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ctl.headline_nonvacuous
