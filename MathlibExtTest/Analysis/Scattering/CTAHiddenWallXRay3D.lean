/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallXRay3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D.exists_tube_off_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D.exists_tube_off_wall

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D.hiddenWall_xray_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D.hiddenWall_xray_eq_zero
