/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamGradient3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.norm_dirDeriv_cutBeam_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.norm_dirDeriv_cutBeam_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.cutBeam_gradient_L2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.cutBeam_gradient_L2_le

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.star_cutBeam_gradient_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.star_cutBeam_gradient_sub

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.exists_continuous_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D.exists_continuous_direction
