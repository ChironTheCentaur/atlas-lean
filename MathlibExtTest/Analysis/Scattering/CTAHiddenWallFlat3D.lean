/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallFlat3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.flat_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.flat_step

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.localRayInjective_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.localRayInjective_flat

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.hiddenWall_potential_eq_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D.hiddenWall_potential_eq_flat
