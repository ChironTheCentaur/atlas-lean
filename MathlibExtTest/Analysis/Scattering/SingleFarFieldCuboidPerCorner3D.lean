/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

/-!
# Tests and axiom guards for `SingleFarFieldCuboidPerCorner3D` (AH22b)

Verifies that every headline theorem in `SingleFarFieldCuboidPerCorner3D` depends strictly
on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.explicit_single_farField_cuboid_stability_3D_perCorner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_single_farField_cuboid_stability_3D_perCorner

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.single_farField_cuboid_uniqueness_3D_perCorner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_farField_cuboid_uniqueness_3D_perCorner

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.explicit_single_farField_cuboid_stability_3D_lippmannSchwinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_single_farField_cuboid_stability_3D_lippmannSchwinger

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.integral_grad_caldCgo_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_grad_caldCgo_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.linearized_calderon_3d_opt_log_stability_from_gradNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_calderon_3d_opt_log_stability_from_gradNorm

/--
info: 'MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D.redteam_publication_upgrades_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms redteam_publication_upgrades_3D_capstone

#check @shapeStabKExpSharp
#check @redteam_publication_upgrades_3D_capstone
