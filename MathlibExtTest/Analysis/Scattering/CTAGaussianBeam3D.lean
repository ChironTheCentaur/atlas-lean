/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeam3D`

Axiom guards for every public result, and a sanity check that the Gaussian product of the two
beams is real and positive.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.dirDeriv_cexp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_cexp

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.dirDeriv_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.dirDeriv_dirDeriv_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_dirDeriv_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaLaplacian_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaLaplacian_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaCarlemanOp_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaLaplacian_star' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaLaplacian_star

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaCarlemanOp_star' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_star

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaCarlemanOp_neg_of_dx0_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_neg_of_dx0_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.dirDeriv_zero_comp_yz2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_zero_comp_yz2

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.ctaCarlemanOp_neg_star_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_neg_star_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.beam_mul_star_beam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beam_mul_star_beam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.sqrt_weighted_integral_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_weighted_integral_add_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.sqrt_weighted_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_weighted_integral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeam3D.sqrt_weighted_integral_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_weighted_integral_sub_mul_le

/-- The beam product weight `e^{iτΨ} conj(e^{iτΨ})` has positive real part. -/
example (τ : ℝ) (Ψ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℂ) (x) :
    0 < (beamExp τ Ψ x * star (beamExp τ Ψ x)).re := by
  rw [beam_mul_star_beam, Complex.ofReal_re]
  exact Real.exp_pos _
