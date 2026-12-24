/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/-!
# Tests and axiom guards for `ExplicitCornerScattering3D` (AH21)

Verifies that every headline theorem in `ExplicitCornerScattering3D` depends strictly
on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.integral_quadrant2D_cornerCgoWave2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_quadrant2D_cornerCgoWave2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.norm_integral_corner_cgo_lower_bound_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_corner_cgo_lower_bound_2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.helmholtz_shiftedCornerCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_shiftedCornerCgoWave

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.norm_integral_shiftedCorner_cgo_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_shiftedCorner_cgo_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.norm_boxBoundaryFluxND_cornerCgoWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxBoundaryFluxND_cornerCgoWave_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.corner_boundary_trace_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_boundary_trace_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.pow_five_div_120_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_five_div_120_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.farFieldComplexExt3D_at_cornerCgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldComplexExt3D_at_cornerCgo

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.explicit_corner_farField_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_corner_farField_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.exists_dir_farField_ge_half_explicitCornerFarFieldLB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dir_farField_ge_half_explicitCornerFarFieldLB

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D.explicit_corner_scattering_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_corner_scattering_3D_capstone

#check @explicit_corner_scattering_3D_capstone
