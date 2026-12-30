/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D`

Axiom guards for every theorem, and a non-vacuity control on `E = ℝ`, `P = π`, `z₀ = 0`:
`b(z, θ, s) = z cos θ cos s`, with `∂_z b = cos θ cos s` (as the map `v ↦ v cos θ cos s`) and
`G₁ = 1`. Every hypothesis of the headline holds, and at `(θ, s) = (2π, π)` both expansions sum to
`-1`, so some coefficient and some coefficient derivative are non-zero.
-/

open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open Real Set

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.continuous_fourier_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_neg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.coeffDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_coeffDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coeffDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.continuous_coeffDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coeffDeriv

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.hasFDerivAt_fourierCoeffOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_fourierCoeffOn

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.continuous_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_slice

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.hasFDerivAt_boxCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_boxCoeff

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.boxDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.four_boxSize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_boxSize_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_db_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_db_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_boxDeriv_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxDeriv_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_boxDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.boxCoeff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxCoeff_zero

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_ampCoeff_le_of_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampCoeff_le_of_C1

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.sup_ampCoeff_le_of_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sup_ampCoeff_le_of_C1

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.hasFDerivAt_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_trunc

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.truncDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.norm_truncDeriv_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncDeriv_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.hasSum_truncDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_truncDeriv

/--
info: 'MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D.smooth_angular_fourier_z_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smooth_angular_fourier_z_dependence

/-- `cos θ cos s` has the box regularity for `P = π`. -/
noncomputable def ccZ : BoxSmooth π fun θ s => ((Real.cos θ * Real.cos s : ℝ) : ℂ) where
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

theorem abs_mul_mul_le {a b : ℝ} (v : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a| * |b| * |v| ≤ |v| :=
  mul_le_of_le_one_left (abs_nonneg v) (by nlinarith [abs_nonneg a, abs_nonneg b])

/-- The control amplitude `b(z, θ, s) = z cos θ cos s`. -/
noncomputable def bZ (z : ℝ) (θ s : ℝ) : ℂ := (z : ℂ) * ((Real.cos θ * Real.cos s : ℝ) : ℂ)

/-- Its `z`-derivative `v ↦ v cos θ cos s`. -/
noncomputable def dbZ (_z : ℝ) (θ s : ℝ) : ℝ →L[ℝ] ℂ :=
  ((Real.cos θ * Real.cos s : ℝ) : ℂ) • Complex.ofRealCLM

theorem dbZ_apply (z θ s v : ℝ) :
    dbZ z θ s v = ((Real.cos θ * Real.cos s : ℝ) : ℂ) * (v : ℂ) := by
  simp [dbZ]

theorem ampC1_ctl : AmpC1 bZ dbZ 1 where
  hasFDeriv z θ s := by
    have := (Complex.ofRealCLM.hasFDerivAt (x := z)).mul_const
      ((Real.cos θ * Real.cos s : ℝ) : ℂ)
    simpa [bZ, dbZ] using this
  cont z := by unfold bZ; fun_prop
  cont_d z := by
    unfold dbZ
    exact (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => Real.cos q.1 * Real.cos q.2)).smul
      (continuous_const (y := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)))
  bound z θ s := by
    unfold dbZ
    refine (norm_smul_le (((Real.cos θ * Real.cos s : ℝ) : ℂ))
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)).trans ?_
    rw [Complex.ofRealCLM_norm, mul_one]
    exact norm_cc_le θ s

/-- `(θ, s) ↦ v cos θ cos s` has the box regularity, with derivatives `≤ ‖v‖`. -/
noncomputable def ampDeriv_ctl : AmpDerivSmooth π dbZ 1 where
  sm z v :=
    { gt := fun θ s => ccZ.gt θ s * v
      gtt := fun θ s => ccZ.gtt θ s * v
      gs := fun θ s => ccZ.gs θ s * v
      gss := fun θ s => ccZ.gss θ s * v
      gtts := fun θ s => ccZ.gtts θ s * v
      gttss := fun θ s => ccZ.gttss θ s * v
      hgt := fun θ s => by simp only [dbZ_apply]; exact (ccZ.hgt θ s).mul_const _
      hgtt := fun θ s => (ccZ.hgtt θ s).mul_const _
      hgs := fun θ s => by simp only [dbZ_apply]; exact (ccZ.hgs θ s).mul_const _
      hgss := fun θ s => (ccZ.hgss θ s).mul_const _
      hgtts := fun θ s => (ccZ.hgtts θ s).mul_const _
      hgttss := fun θ s => (ccZ.hgttss θ s).mul_const _
      cont := by simp only [dbZ_apply]; exact ccZ.cont.mul continuous_const
      cont_tt := ccZ.cont_tt.mul continuous_const
      cont_ss := ccZ.cont_ss.mul continuous_const
      cont_ttss := ccZ.cont_ttss.mul continuous_const
      per_t := fun s => by simp only [dbZ_apply]; rw [ccZ.per_t]
      per_tt := fun s => by rw [ccZ.per_tt]
      per_s := fun θ => by simp only [dbZ_apply]; rw [ccZ.per_s]
      per_ss := fun θ => by rw [ccZ.per_ss]
      per_tts := fun θ => by rw [ccZ.per_tts]
      per_ttss := fun θ => by rw [ccZ.per_ttss] }
  hss z v θ s := by
    simp only [ccZ, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_mul_mul_le v (abs_cos_le_one θ) (by rw [abs_neg]; exact abs_cos_le_one s)
  htt z v θ s := by
    simp only [ccZ, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_mul_mul_le v (by rw [abs_neg]; exact abs_cos_le_one θ) (abs_cos_le_one s)
  httss z v θ s := by
    simp only [ccZ, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_mul_mul_le v (by rw [abs_neg]; exact abs_cos_le_one θ)
      (by rw [abs_neg]; exact abs_cos_le_one s)

theorem norm_mul_le_norm (z : ℝ) {f : ℝ → ℝ → ℂ} (hf : ∀ θ s, ‖f θ s‖ ≤ 1) (θ s : ℝ) :
    ‖(z : ℂ) * f θ s‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf θ s)

/-- **Non-vacuity.** Every hypothesis of the B-2b headline holds for the control, and both the
coefficients at `z = 1` and their derivatives in the direction `v = 1` are not all zero. -/
theorem headline_nonvacuous_z :
    (∃ q : ℤ × ℤ, boxCoeff pi_pos (bZ 1) q.1 q.2 ≠ 0) ∧
      ∃ q : ℤ × ℤ, boxDeriv π dbZ 1 q.1 q.2 1 ≠ 0 := by
  have hgss : ∀ θ s, ‖((Real.cos θ * -Real.cos s : ℝ) : ℂ)‖ ≤ 1 := fun θ s => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
    nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]
  have hgtt : ∀ θ s, ‖((-Real.cos θ * Real.cos s : ℝ) : ℂ)‖ ≤ 1 := fun θ s => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
    nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]
  have hgttss : ∀ θ s, ‖((-Real.cos θ * -Real.cos s : ℝ) : ℂ)‖ ≤ 1 := fun θ s => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_neg]
    nlinarith [abs_cos_le_one θ, abs_cos_le_one s, abs_nonneg (Real.cos θ), abs_nonneg (Real.cos s)]
  have h := smooth_angular_fourier_z_dependence pi_pos (L := 1) ampC1_ctl ampDeriv_ctl
    (z₀ := 0) (fun θ s => by simp [bZ]) (fun z => ccZ.const_mul (z : ℂ))
    (fun z => ⟨‖z‖, norm_mul_le_norm z norm_cc_le, norm_mul_le_norm z hgss,
      norm_mul_le_norm z hgtt, norm_mul_le_norm z hgttss⟩)
  have hθ : 2 * π ∈ Ioc 0 (2 * π) := ⟨two_pi_pos, le_rfl⟩
  have hs : π ∈ Ioc (-π) π := ⟨by linarith [pi_pos], le_rfl⟩
  obtain ⟨hb, hd⟩ := h.2.2.2.2 1 1 (2 * π) hθ π hs
  constructor
  · by_contra! hne
    have h0 : HasSum (fun q : ℤ × ℤ => boxCoeff pi_pos (bZ 1) q.1 q.2 *
        (eT q.1 (2 * π) * eS π q.2 π)) 0 := by simp [hne]
    have := hb.unique h0
    simp [bZ] at this
  · by_contra! hne
    have h0 : HasSum (fun q : ℤ × ℤ => boxDeriv π dbZ 1 q.1 q.2 1 *
        (eT q.1 (2 * π) * eS π q.2 π)) 0 := by simp [hne]
    have := hd.unique h0
    simp [dbZ_apply] at this
