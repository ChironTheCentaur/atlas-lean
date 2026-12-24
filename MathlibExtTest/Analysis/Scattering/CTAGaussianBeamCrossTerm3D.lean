/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamCrossTerm3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.integral_gauss_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_gauss_R2

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.setIntegral_gauss_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_gauss_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.crossProfile_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossProfile_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.norm_cutBeam_le_gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutBeam_le_gauss

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.cutBeam_cross_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBeam_cross_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.tendsto_cutBeam_cross_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cutBeam_cross_integral

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.exists_transversalPatch_of_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transversalPatch_of_crossing

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D.exists_transversalPatch_of_tubeCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transversalPatch_of_tubeCrossing
