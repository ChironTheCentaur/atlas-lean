/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D

/-!
# Tests and axiom guards for `RotatedCuboidSingleFarField3D` (AH31)

Verifies every public theorem in `RotatedCuboidSingleFarField3D` depends strictly on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidLocal_origin_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidLocal_origin_add

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.origin_add_rot_rotCuboidLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms origin_add_rot_rotCuboidLocal

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.continuous_rotCuboidLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_rotCuboidLocal

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.measurableSet_rotCuboidSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurableSet_rotCuboidSet

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.isClosed_rotCuboidClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isClosed_rotCuboidClosure

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidSet_subset_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidSet_subset_closure

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidMinSide_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidMinSide_pos

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidMinSide_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidMinSide_le

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidVertex_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidVertex_mem

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidVertexSet_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidVertexSet_subset

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidProj_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidProj_mem

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.inner_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_R3

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_sq_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_R3

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.inner_sub_rotCuboidProj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_sub_rotCuboidProj_le

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidDistTo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidDistTo_le

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidDistTo_eq_infDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidDistTo_eq_infDist

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidClosure_combo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidClosure_combo

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidDistTo_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidDistTo_convex

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidDistTo_le_sup_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidDistTo_le_sup_vertex

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidClosure_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidClosure_nonempty

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidClosure_isBounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidClosure_isBounded

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboid_hausdorffEDist_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboid_hausdorffEDist_ne_top

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidHausdorffDist_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidHausdorffDist_eq

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboidVertexFrame_symm_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboidVertexFrame_symm_coord

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboid_exists_max_vertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboid_exists_max_vertex

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotCuboid_separation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotCuboid_separation_3D

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.tiltMu_props' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiltMu_props

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.tiltBasis_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiltBasis_orthonormal

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.tiltBasis_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiltBasis_one

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_basisCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_basisCgoWave

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.continuous_basisCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_basisCgoWave

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.basisCgoCoef_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms basisCgoCoef_re

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.basisCgoWave_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms basisCgoWave_eq_prod

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.integral_octant3D_cexp_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_octant3D_cexp_prod

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.integral_octant3D_basisCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_octant3D_basisCgoWave

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.integrableOn_octant3D_basisCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrableOn_octant3D_basisCgoWave

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_integral_octant3D_basisCgoWave_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_integral_octant3D_basisCgoWave_ge

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.integral_octant3D_exp_neg_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_octant3D_exp_neg_inner

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.integral_octant3D_norm_basisCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_octant3D_norm_basisCgoWave

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_mul_norm_basisCgoWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_mul_norm_basisCgoWave_le

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.volume_real_le_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms volume_real_le_of_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_integral_tilt_diff_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_integral_tilt_diff_ge

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.norm_integral_tilt_diff_ge_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_integral_tilt_diff_ge_sharp

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.farFieldComplexExt3D_at_basisCgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms farFieldComplexExt3D_at_basisCgo

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.explicit_single_farField_rotCuboid_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms explicit_single_farField_rotCuboid_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.single_farField_rotCuboid_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms single_farField_rotCuboid_uniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.explicit_single_farField_rotCuboid_stability_3D_lippmannSchwinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms explicit_single_farField_rotCuboid_stability_3D_lippmannSchwinger

/-- info: 'MathlibExt.Analysis.Scattering.RotatedCuboidSingleFarField3D.rotated_cuboid_single_farField_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rotated_cuboid_single_farField_3D_capstone
