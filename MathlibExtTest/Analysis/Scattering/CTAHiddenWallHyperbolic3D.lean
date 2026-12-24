/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallHyperbolic3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.line_moments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.line_moments

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.isBoundedContDiff_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.isBoundedContDiff_hyp

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_clairaut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_clairaut

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_y1_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_y1_monotone

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_eq_hypGeod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.flow_eq_hypGeod

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.ray_integral_hypGeod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.ray_integral_hypGeod

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.localRayInjective_hyperbolic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.localRayInjective_hyperbolic

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.gaussCurv2D_hypWallFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.gaussCurv2D_hypWallFactor

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.hiddenWall_conductivity_eq_hyperbolic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.hiddenWall_conductivity_eq_hyperbolic
