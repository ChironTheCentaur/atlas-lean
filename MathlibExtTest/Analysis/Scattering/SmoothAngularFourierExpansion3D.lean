/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D`

Axiom guards for every theorem, and a non-vacuity control: `cos θ cos s` on the box with `P = π`
satisfies `BoxSmooth`, and the headline's hypotheses hold for `b(z, θ, s) = ‖z‖ cos θ cos s`
(`z₀ = 0`, `G₀ = 1`), where the expansion sums to `-1` at `(z, θ, s) = (1, 2π, π)`, so not every
coefficient vanishes.
-/

open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open Real Set

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_fourier_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_apply

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_fourierCoeffOn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierCoeffOn_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.fourierCoeffOn_two_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeffOn_two_deriv

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.le_two_mul_div_one_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_two_mul_div_one_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_fourierCoeffOn_le_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierCoeffOn_le_decay

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.hasSum_fourierCoeffOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_fourierCoeffOn

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.continuous_fourier_coe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_coe

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.integral_integral_swap_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_integral_swap_box

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.boxCoeff_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxCoeff_swap

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.BoxSmooth.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BoxSmooth.const_mul

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.sq_two_P_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_two_P_div

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_sCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.boxCoeff_eq_tt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxCoeff_eq_tt

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_boxCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.wt_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wt_pos

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.summable_wt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_wt

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_boxCoeff_le_wt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxCoeff_le_wt

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.continuous_sCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_sCoeff

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.hasSum_boxCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_boxCoeff

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.summable_wt_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_wt_prod

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.tsum_wt_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_wt_prod

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.sum_wt_prod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_wt_prod_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_sum_boxCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sum_boxCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.ampConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.norm_ampCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.sup_ampCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sup_ampCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D.smooth_angular_fourier_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smooth_angular_fourier_expansion

/-- `cos θ cos s` has the box regularity for `P = π`. -/
noncomputable def cosCos : BoxSmooth π fun θ s => ((Real.cos θ * Real.cos s : ℝ) : ℂ) where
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

theorem abs_cos_mul_le (x y : ℝ) : ‖((Real.cos x * Real.cos y : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  nlinarith [abs_cos_le_one x, abs_cos_le_one y, abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

/-- The amplitude of the control: `b(z, θ, s) = ‖z‖ cos θ cos s` on `E = ℝ`. -/
noncomputable def bCtl (z : ℝ) (θ s : ℝ) : ℂ := (‖z‖ : ℂ) * ((Real.cos θ * Real.cos s : ℝ) : ℂ)

theorem bound_ctl (z : ℝ) {f : ℝ → ℝ → ℂ} (hf : ∀ θ s, ‖f θ s‖ ≤ 1) (θ s : ℝ) :
    ‖(‖z‖ : ℂ) * f θ s‖ ≤ 1 * ‖z - 0‖ := by
  rw [norm_mul, Complex.norm_real, norm_norm, sub_zero, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf θ s)

/-- **Non-vacuity.** Every hypothesis of the headline holds for the control amplitude, and the
expansion is not the zero expansion. -/
theorem headline_nonvacuous :
    ∃ q : ℤ × ℤ, boxCoeff pi_pos (bCtl 1) q.1 q.2 ≠ 0 := by
  have h := smooth_angular_fourier_expansion pi_pos (fun z => cosCos.const_mul (‖z‖ : ℂ))
    (z₀ := (0 : ℝ)) (G₀ := 1) (L := 1) zero_le_one zero_le_one
    (fun z θ s => bound_ctl z (fun θ s => abs_cos_mul_le θ s) θ s)
    (fun z θ s => bound_ctl z (f := fun θ s => ((Real.cos θ * -Real.cos s : ℝ) : ℂ))
      (fun θ s => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
        nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ),
          abs_nonneg (Real.cos s)]) θ s)
    (fun z θ s => bound_ctl z (f := fun θ s => ((-Real.cos θ * Real.cos s : ℝ) : ℂ))
      (fun θ s => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
        nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ),
          abs_nonneg (Real.cos s)]) θ s)
    (fun z θ s => bound_ctl z (f := fun θ s => ((-Real.cos θ * -Real.cos s : ℝ) : ℂ))
      (fun θ s => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_neg]
        nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ),
          abs_nonneg (Real.cos s)]) θ s)
  have hs := h.1 1 (2 * π) ⟨two_pi_pos, le_rfl⟩ π ⟨by linarith [pi_pos], le_rfl⟩
  by_contra! hne
  have h0 : HasSum (fun q : ℤ × ℤ => boxCoeff pi_pos (bCtl 1) q.1 q.2 *
      (eT q.1 (2 * π) * eS π q.2 π)) 0 := by
    simp [hne]
  have := hs.unique h0
  simp at this
