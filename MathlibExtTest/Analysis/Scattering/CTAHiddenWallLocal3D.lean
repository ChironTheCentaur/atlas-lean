/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallLocal3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.moments_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.moments_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.eq_zero_of_moments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.eq_zero_of_moments

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.integral_moment_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.integral_moment_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.hiddenWall_potential_eq_of_localRayInjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D.hiddenWall_potential_eq_of_localRayInjective
