/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamResidual3D`

Axiom guards for every public result.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.contDiff_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_pd1_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_pd1_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_pd1_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_pd1_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_pd2_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_pd2_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_pd2_tubeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_pd2_tubeF

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.contDiff_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd1_pd1_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd1_pd1_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd2_pd1_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd2_pd1_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.pd_pd2_tubeAmpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd2_tubeAmpG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.contDiff_xPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_xPhase

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.differentiable_xPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_xPhase

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.dirDeriv_xPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_xPhase

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.norm_xPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_xPhase

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.dirDeriv_xPhase_mul_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_xPhase_mul_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.dirDeriv_xPhase_mul_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_xPhase_mul_succ

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.ctaLaplacian_xPhase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaLaplacian_xPhase_mul

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.ctaGradPair_xPhase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaGradPair_xPhase_mul

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.contDiff_tubePsi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_tubePsi

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.ctaLaplacian_tubePsi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaLaplacian_tubePsi

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.ctaCarlemanOp_tubeBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_tubeBeam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.norm_tubeLap_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tubeLap_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.norm_ctaCarlemanOp_tubeBeam_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaCarlemanOp_tubeBeam_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.ctaCarlemanOp_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D.norm_ctaCarlemanOp_quarter_tubeBeam_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaCarlemanOp_quarter_tubeBeam_le
