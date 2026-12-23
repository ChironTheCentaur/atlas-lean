/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamEikonal2D`

Axiom guards for every public result, and a check that the flat chart (`h⁻¹ = I`, `β = 0`)
with the exact Riccati solution `H = i / (1 + i t)` has zero eikonal defect on the curve.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.tubeEikonal_sub_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tubeEikonal_sub_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.tubeEikonal_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tubeEikonal_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.tubeGrad_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tubeGrad_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.tubeTransport_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tubeTransport_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.norm_cexp_tubePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_tubePhase

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D.exists_jacobi_riccati_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_jacobi_riccati_bounds

/-- On the curve (`s = 0`) the eikonal form is exactly `g₁₁`. -/
example (g₁₁ g₁₂ g₂₂ : ℝ) (H H' : ℂ) : tubeEikonal g₁₁ g₁₂ g₂₂ 0 H H' = g₁₁ := by
  simp [tubeEikonal]

/-- Flat chart, `β = 0`: the eikonal defect is the pure `s⁴` term `(H'/2)² s⁴`. -/
example (s : ℝ) (H : ℂ) :
    tubeEikonal 1 0 1 s H (-(H ^ 2)) - 1 = (-(H ^ 2) / 2) ^ 2 * (s : ℂ) ^ 4 := by
  rw [tubeEikonal_sub_one_eq (β := 0) (by simp)]
  push_cast; ring
