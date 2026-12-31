/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D`
-/

open MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D
open MeasureTheory Real
open scoped FourierTransform InnerProductSpace SchwartzMap LineDeriv ContDiff

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.measurePreserving_shear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_shear

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_gauss_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gauss_shift

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_sliceGauss_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sliceGauss_shift

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integrable_shearInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_shearInt

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.fourier_eq_zero_of_lineIntegral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_zero_of_lineIntegral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integrable_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_line

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.integral_fderiv_line_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_line_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.exists_ne_zero_inner_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_inner_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D.eq_zero_of_vBlock_lineIntegral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_vBlock_lineIntegral_eq_zero

/-- Smoke test: the zero function satisfies the hypothesis, and the headline returns `0`. -/
example : (0 : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) = 0 :=
  eq_zero_of_vBlock_lineIntegral_eq_zero 0 fun z d e => by simp [vBlock]

/-- The Gaussian section integral at `a = 0`, `c = 1` is `√π`. -/
example : ∫ s : ℝ, Real.exp (-(0 - s * 1) ^ 2) = √π := by
  simpa using integral_gauss_shift 0 1

/-- Every vector of `ℝ³` (here `0`) has a nonzero orthogonal vector. -/
example : ∃ d : EuclideanSpace ℝ (Fin 3), d ≠ 0 ∧ ⟪d, 0⟫_ℝ = 0 :=
  exists_ne_zero_inner_eq_zero 0

/-- Non-vacuity control (review N3): ONE direction is not enough. `g = ∂_d φ`, for a bump `φ`,
is a nonzero Schwartz function whose line integrals in direction `d` all vanish, so the slice
step only gives `𝓕 g = 0` on `d^⊥` and the headline genuinely uses every direction. -/
example : ∃ g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), g ≠ 0 ∧
    ∀ z, ∫ s : ℝ, g (z + s • EuclideanSpace.single 0 1) = 0 := by
  set d : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with hd_def
  have hnd : ‖d‖ = 1 := by simp [hd_def]
  have hd : d ≠ 0 := fun h => by simp [h] at hnd
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : ContDiff ℝ ∞ (fun x => ((b x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport (fun x => ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := hs.toSchwartzMap hc
  refine ⟨∂_{d} φ, ?_, fun z => ?_⟩
  · intro h0
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (s • d)) 0 s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => s • d) d s := by
        simpa using (hasDerivAt_id s).smul_const d
      have h2 := (φ.differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
      have e : fderiv ℝ φ (s • d) d = 0 := by
        rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, h0]; rfl
      rwa [e] at h2
    have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) 0 3
    have h0' : φ ((0 : ℝ) • d) = 1 := by
      simp only [zero_smul]
      change ((b 0 : ℝ) : ℂ) = 1
      rw [b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]; simp
    have h3 : φ ((3 : ℝ) • d) = 0 := by
      change ((b ((3 : ℝ) • d) : ℝ) : ℂ) = 0
      rw [b.zero_of_le_dist (by
        change (2 : ℝ) ≤ dist ((3 : ℝ) • d) 0
        rw [dist_zero_right, norm_smul, hnd]; norm_num)]; simp
    rw [h0', h3] at hconst
    exact one_ne_zero hconst
  · simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using integral_fderiv_line_eq_zero φ z hd
