/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D

/-!
# Periodic Metamaterial Bloch Tomography in 3D: API Checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D

open MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_add

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_zero_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_zero_left

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_neg_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_neg_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.inner_recVec_latVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_recVec_latVec

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_recVec_latVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_recVec_latVec

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_add_recVec_latVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_add_recVec_latVec

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_iff_isPeriodicCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_iff_isPeriodicCell

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_iff_exists_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_iff_exists_periodic

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_add_recVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_add_recVec

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.inner_latVec_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_latVec_single

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.recVec_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recVec_apply

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.exists_recVec_of_isBloch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_recVec_of_isBloch

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.existsUnique_brillouinZone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_brillouinZone

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.recVec_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recVec_add

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.recVec_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recVec_neg

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.existsUnique_isBloch_brillouinZone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_isBloch_brillouinZone

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integral_Icc_cexp_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Icc_cexp_grid

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.pw_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_toLp

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.setIntegral_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_box

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integral_box_pw_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_box_pw_grid

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.continuous_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.box_eq_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_eq_image

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isCompact_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_box

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.measurableSet_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_box

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.gridVec_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridVec_sub

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.gridVec_nsmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridVec_nsmul

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isPeriodicCell_perContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPeriodicCell_perContrast

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.perContrast_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perContrast_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_bornSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_bornSource

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isBloch_pw_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBloch_pw_iff

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integrableOn_box_pw_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_box_pw_mul

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.braggData_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms braggData_grid

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.sqrt_mul_sqrt_sub_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_mul_sqrt_sub_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.sq_sqrt_sub_sub_sq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_sqrt_sub_sub_sq_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.cdot_rayleighVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdot_rayleighVec

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.helmholtz_rayleighHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_rayleighHarmonic

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_cgoPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.inner_rayleighVec_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_rayleighVec_im

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_rayleighHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rayleighHarmonic

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_rayleighHarmonic_propagating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rayleighHarmonic_propagating

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_rayleighHarmonic_evanescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rayleighHarmonic_evanescent

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.tendsto_rayleighHarmonic_evanescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_rayleighHarmonic_evanescent

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.rayleighHarmonic_add_tlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighHarmonic_add_tlat

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.finite_propagatingOrders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_propagatingOrders

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integrable_mul_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_pw

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_crystal_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_crystal_grid

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_crystal_offBragg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_crystal_offBragg

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.defectRecon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms defectRecon_eq

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.norm_defectRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_defectRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.crystalContrast_bragg_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crystalContrast_bragg_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_bragg_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_bragg_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.zero_mem_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_mem_box

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.braggDefect_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms braggDefect_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.continuous_gridSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gridSum

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integrable_voxelDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_voxelDefect

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_voxelDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_voxelDefect

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.voxelDefect_unique_of_offBragg_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxelDefect_unique_of_offBragg_data

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.cellSet_eq_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cellSet_eq_image

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.isCompact_cellSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_cellSet

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integrable_cellDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cellDefect

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_cellDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_cellDefect

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.integral_cell_cexp_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cell_cexp_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.single_ne_nsmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_ne_nsmul

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.bornData_cellDefect_single_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_cellDefect_single_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D.one_defect_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_defect_witness

end MathlibExtTest.Analysis.Scattering.PeriodicMetamaterialBlochTomography3D
