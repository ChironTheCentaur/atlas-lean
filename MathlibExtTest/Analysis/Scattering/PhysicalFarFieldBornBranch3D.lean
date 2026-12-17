/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D

/-!
# Physical Born branch from far fields on `S² × S²`: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PhysicalFarFieldBornBranch3D

open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.norm_helmholtzVolumeBilin_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.isUnit_one_sub_of_greenBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_of_greenBound

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.farFieldSystem_totalField_eq_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldSystem_totalField_eq_physical

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.farField_eq_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_eq_physical

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.greenBound_mul_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenBound_mul_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.norm_sub_le_of_physicalFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_physicalFarField

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.eq_of_physicalFarField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_physicalFarField_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.exists_physical_stability_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_physical_stability_radius

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.voxel_norm_sub_le_of_physicalFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_norm_sub_le_of_physicalFarField

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.voxel_exists_physical_stability_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxel_exists_physical_stability_radius

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.hat_exists_physical_stability_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hat_exists_physical_stability_radius

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D.physical_diffraction_tomography_3D_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_farField

end MathlibExtTest.Analysis.Scattering.PhysicalFarFieldBornBranch3D
