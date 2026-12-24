/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D

set_option autoImplicit false

/-! # Tests for `CTAHiddenWallConductivity3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.wt_mul_ctaLaplacian_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.wt_mul_ctaLaplacian_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.conductivity_eq_of_potential_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.conductivity_eq_of_potential_eq

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.hiddenWall_conductivity_eq_of_localRayInjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.hiddenWall_conductivity_eq_of_localRayInjective

/--
info: 'MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.hiddenWall_conductivity_eq_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.hiddenWall_conductivity_eq_flat
