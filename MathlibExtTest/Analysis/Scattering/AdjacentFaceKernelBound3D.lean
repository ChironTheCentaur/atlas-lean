/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

/-! Axiom checks for `AdjacentFaceKernelBound3D` (AH106a P6, step A and the final theorem). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDirichletLift_bounds_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDirichletLift_bounds_indep

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDtNPairing_bounds_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDtNPairing_bounds_indep

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hasSameBdryTraceR_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hasSameBdryTraceR_of_bdry

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDtNPairing_congr_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.weakAnisoDtNPairing_congr_bdry

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.affineLayer_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.affineLayer_mono

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isOpen_supNorm3_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isOpen_supNorm3_lt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.affineFn_mem_of_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.affineFn_mem_of_layer

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refBump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refBump

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_refPhi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_refPhi

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refPhi_bnd

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_affineFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_affineFn

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_refSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_refSqrt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_bnd

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.le_of_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.le_of_layer

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.refSqrt_layer

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgePt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.swap01_edgePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.swap01_edgePt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_swap01_sub_edgePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_swap01_sub_edgePt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.abs_coord_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.abs_coord_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_le_sum_abs3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_le_sum_abs3

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.patch

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isCompact_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isCompact_patch

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.patch_fst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.patch_fst_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_facePt_sub_edgePt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_facePt_sub_edgePt_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bumpS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bumpS

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bumpB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bumpB

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_lt_of_bump_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_lt_of_bump_ne

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eventuallyEq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eventuallyEq_one

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_bd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_bd

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_one_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_one_near

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_zero_of_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_zero_of_coord

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_lapR_liftS_le_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_lapR_liftS_le_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_interior_liftS_le_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_interior_liftS_le_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_lapR_liftS_swap_le_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_abs_lapR_liftS_swap_le_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.D1

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.abs_sub_le_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.abs_sub_le_of_tendsto

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.D1_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.D1_swap

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.boxPoint_eq_xN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.boxPoint_eq_xN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_zero_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_eq_zero_of_norm

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.boxCube_subset_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.boxCube_subset_Icc

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integrableOn_boxCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integrableOn_boxCube

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_abs_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bump_abs_le_one

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_laplace_edge_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_laplace_edge_formula

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_chiN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_chiN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN_zero

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.chiN_half

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win1

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win2

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.eq_zero_of_notMem_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.eq_zero_of_notMem_win

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.prodFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.prodFn

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.tsupport_prodFn_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.tsupport_prodFn_subset

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.tsupport_subset

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.lt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.contDiff

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.hasCompactSupport

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integral_abs_mul_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integral_abs_mul_prod

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.integrable_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.integrable_prod

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.integral_abs_prodFn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.integral_abs_prodFn_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.faceL1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.IsPatchTest.faceL1_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.sepTest_comp_faceIso1_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.sepTest_comp_faceIso1_symm

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.sepTest_comp_faceIso0_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.sepTest_comp_faceIso0_symm

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.gIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.gIn

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hOut

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bdry_coords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.bdry_coords

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.trace_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.trace_in

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.trace_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.trace_out

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_in

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_out

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_sepIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_sepIn

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_sepOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.contDiff_sepOut

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_pairing_edge_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_pairing_edge_formula

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeE

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeF

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeF_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeF_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_xN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_xN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousAt_kerN_xN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousAt_kerN_xN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousOn_edgeE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousOn_edgeE

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousOn_edgeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuousOn_edgeF

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_mul_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_mul_of_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.tsupport_prodTest_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.tsupport_prodTest_subset

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_prodTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.continuous_prodTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hasCompactSupport_prodTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.hasCompactSupport_prodTest

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integrable_prodTest_mul_edgeE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.integrable_prodTest_mul_edgeE

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win1_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win1_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.win2_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.supNorm3_xN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.supNorm3_xN_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.supNorm3_facePt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.supNorm3_facePt_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgeIntegral_sub_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_sub_edgePt_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.norm_sub_edgePt_lt

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_in_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_in_of

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_out_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.vanishesOffPatch_out_of

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_edgeF_product_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.exists_edgeF_product_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edge_kernel_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edge_kernel_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isBoxBdryPoint_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.isBoxBdryPoint_of

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.adjacent_face_calderon_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.adjacent_face_calderon_unique

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.adjacent_face_calderon_unique_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.adjacent_face_calderon_unique_nonvacuous
