/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D

/-!
# Tests and axiom guards for `ExplicitSingleFarFieldShapeStability3D` (AH22)

Verifies that every headline theorem in `ExplicitSingleFarFieldShapeStability3D` depends strictly
on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.integral_octant3D_anisoCornerCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_octant3D_anisoCornerCgoWave

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.norm_integral_octant3D_anisoCornerCgoWave_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_octant3D_anisoCornerCgoWave_ge

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.norm_anisoCornerCgoWave_le_on_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_anisoCornerCgoWave_le_on_sep

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.cuboidDist_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cuboidDist_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.cuboid_isolation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cuboid_isolation_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.rect_isolation_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rect_isolation_2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.norm_integral_twoCuboid_diff_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_twoCuboid_diff_ge

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.explicit_single_farField_cuboid_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_single_farField_cuboid_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.explicit_single_farField_cuboid_double_log_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_single_farField_cuboid_double_log_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.single_farField_cuboid_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_farField_cuboid_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.explicit_boundary_cauchy_single_log_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_boundary_cauchy_single_log_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.explicit_single_far_field_shape_stability_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_single_far_field_shape_stability_3D_capstone

#check @explicit_single_far_field_shape_stability_3D_capstone
