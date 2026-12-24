/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamGlue3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.norm_ctaCarlemanOp_cutBeam_sub_tube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ctaCarlemanOp_cutBeam_sub_tube_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.cutBeam_residual_sub_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_residual_sub_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.sum_cutBeam_trDefect_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_cutBeam_trDefect_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.gluedBeam_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gluedBeam_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.gluedBeam_L2_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gluedBeam_L2_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.gluedBeam_beam_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gluedBeam_beam_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.ctaCarlemanOp_neg_star_gluedBeam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaCarlemanOp_neg_star_gluedBeam

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D.star_gluedBeam_beam_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_gluedBeam_beam_bounds
