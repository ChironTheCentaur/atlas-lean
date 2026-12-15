/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D

/-!
# Nonlinear Kerr-Medium 3D Helmholtz Tomography: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D`
and confirms it depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.NonlinearKerrMediumTomography3D

open MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_kerr_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_kerr_apply_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_effContrast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_effContrast_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_effContrast_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_effContrast_sub_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_lsMap_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_lsMap_sub_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_lsMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_lsMap_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.kerrField_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.kerrField_unique
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.exists_unique_kerrField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.exists_unique_kerrField
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.exists_unique_kerrField_of_norm_u₀_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.exists_unique_kerrField_of_norm_u₀_le_one
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornFloor_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornFloor_mul
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornFloor_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornFloor_mono
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_kerrField_sub_incident_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_kerrField_sub_incident_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornData_eq
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_data_sub_bornData_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_data_sub_bornData_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepLin_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepLin_add
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepKerr_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepKerr_add
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepLin_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepLin_born
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepKerr_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepKerr_born
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepLin_bornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepLin_bornData
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.sepKerr_bornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.sepKerr_bornData
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornData_single_intensity_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornData_single_intensity_ambiguity
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornData_two_intensity_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornData_two_intensity_injective
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_sepLin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_sepLin_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.norm_sepKerr_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.norm_sepKerr_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.joint_inversion_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.joint_inversion_stability
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.bornFloor_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.bornFloor_nonneg
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.joint_recovery_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.joint_recovery_of_bounds
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.KerrSystem.exists_small_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KerrSystem.exists_small_scaling
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.ae_norm_lInfR3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_lInfR3_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerrRaw_ae_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrRaw_ae_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.aestronglyMeasurable_kerrRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_kerrRaw
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.memLp_kerrRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_kerrRaw
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.toLp_kerrRaw_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toLp_kerrRaw_mem
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerrMul_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrMul_coeFn
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.norm_kerrMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kerrMul_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.norm_kerrMul_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kerrMul_sub_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerrMul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrMul_smul
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.supportedL2_ae_eq_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportedL2_ae_eq_indicator
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerrMul_incidentPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerrMul_incidentPlaneWave
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerr3D_lippmannSchwinger_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr3D_lippmannSchwinger_ae
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.spatialRetract_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialRetract_apply
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.norm_spatialRetract_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialRetract_le
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.spatialProj_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialProj_empty
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.spectralProj_compl_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_compl_empty
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.spatialRetract_bornOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialRetract_bornOp
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerr3D_joint_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr3D_joint_recovery
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.exists_ne_zero_lInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_lInfR3
/--
info: 'MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D.kerr3D_joint_recovery_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr3D_joint_recovery_nonvacuous

end MathlibExtTest.Analysis.Scattering.NonlinearKerrMediumTomography3D
