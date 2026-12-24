/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamCutoff3D`

Axiom guards for every public result.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.ctaCarlemanOp_tubeBeamG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_tubeBeamG

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.contDiff_cutAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutAmp

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.pd_cutAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_cutAmp

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.norm_ctaCarlemanOp_cutBeam_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaCarlemanOp_cutBeam_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.dirDeriv_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.ctaCarlemanOp_congr_nhds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_congr_nhds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.ctaCarlemanOp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.dT_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dT_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.chart_congr_nhds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_congr_nhds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.exists_contDiff_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_contDiff_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.continuous_ctaCarlemanOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_ctaCarlemanOp

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.cutW_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutW_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.contDiff_cutW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutW

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.contDiff_cutBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutBeam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.ctaCarlemanOp_cutBeam_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_cutBeam_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.cutBeam_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.norm_cutBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutBeam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.norm_ctaCarlemanOp_cutBeam_tube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaCarlemanOp_cutBeam_tube_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.cutBeam_zero_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_zero_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.ctaCarlemanOp_neg_star_cutBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_neg_star_cutBeam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.cutBeam_mul_star_cutBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_mul_star_cutBeam
