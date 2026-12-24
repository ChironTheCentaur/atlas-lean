/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTATensorPairs3D`

Checks of the symbol and axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D

/-- The covector `ζ` is null for the dual metric of `dx₀² + e^{2μ} dx'²`:
`ζ₀² + e^{-2μ}(ζ₁² + ζ₂²) = 0`. -/
example (μ : R2 → ℝ) (φ : ℝ) (x : R3) :
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * complexCovec μ φ x 0 ^ 2 + complexCovec μ φ x 1 ^ 2 +
      complexCovec μ φ x 2 ^ 2 = 0 := by
  have h1 : ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) ^ 2 = ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; norm_num
  have h2 : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  have e0 : complexCovec μ φ x 0 = 1 := rfl
  have e1 : complexCovec μ φ x 1 =
    -(Complex.I * ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ)) := rfl
  have e2 : complexCovec μ φ x 2 =
    -(Complex.I * ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ)) := rfl
  rw [e0, e1, e2]
  linear_combination (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) ^ 2 *
    (((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2)) * Complex.I_sq -
    ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) ^ 2 * h2 - h1

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.dT_inverse_on_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.dT_inverse_on_curve

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.tendsto_gluedBeam_pair_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.tendsto_gluedBeam_pair_weights

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.exists_tensor_beam_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D.exists_tensor_beam_pair
