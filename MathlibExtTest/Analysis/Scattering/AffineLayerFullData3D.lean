/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AffineLayerFullData3D

/-! Axiom checks for `AffineLayerFullData3D` (AH106a, seventh rung). -/

open MathlibExt.Analysis.Scattering.AffineLayerFullData3D

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.h1_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms h1_ext

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.integrable_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_norm_sq

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.boxNorm_eq_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxNorm_eq_norm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.sqrt_grad_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_grad_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.sqrt_val_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_val_le_norm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.norm_le_of_coeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_le_of_coeff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.continuous_integral_mul_h1c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_integral_mul_h1c

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bdryForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryForm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bdryForm_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryForm_comm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bdryForm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryForm_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bdryForm_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryForm_sub_left

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.integral_abs_h1c_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_abs_h1c_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_integral_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_bdryForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_bdryForm_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.LayerSupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LayerSupported

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.gradVec_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_inv

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bilin_iso_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_iso_eq

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayer.ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayer.ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayer.inv_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayer.inv_contDiff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bilin_mul_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_mul_layer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bilin_mul_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_mul_lift

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_pairing_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.dtnGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dtnGap

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.mulDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulDiff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.traceDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms traceDiff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.mulDiff_sub_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulDiff_sub_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.LayersClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LayersClose

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.bilin_mulDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_mulDiff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.mulDiff_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mulDiff_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.norm_inv_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_inv_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.fluxConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fluxConst

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.flux_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flux_compare

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.traceDiff_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms traceDiff_layer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_bilin_traceDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_bilin_traceDiff_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.valConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms valConst

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.val_mulDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms val_mulDiff_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.collarCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collarCut

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.contDiff_collarCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_collarCut

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.gradVec_collarCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_collarCut

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_gradVec_collarCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_gradVec_collarCut_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.collarCut_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collarCut_core

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.collarCut_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collarCut_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_collarCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_collarCut_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.energy_young' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms energy_young

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.energy_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms energy_sum

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.collar_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collar_energy

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_bilin_collar_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_bilin_collar_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_dtnGap_le_of_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnGap_le_of_frame

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.frame_small_of_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms frame_small_of_layer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.exists_div_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_div_test

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.norm_inv_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_inv_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_flux_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_flux_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.ball_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ball_start

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.exists_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_pass

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.dtnGap_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dtnGap_symm

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.dtnGap_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dtnGap_smul_right

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.dtnGap_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dtnGap_smul_left

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.abs_dtnGap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnGap_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.dtnGap_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dtnGap_scale

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.full_data_of_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_data_of_patches

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayerClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayerClass

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.supNorm3_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms supNorm3_of_bdry

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.mem_closedBox_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_closedBox_iff

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayerClass.contDiff_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayerClass.contDiff_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.slopeConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slopeConst

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayerClass.exists_affineLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayerClass.exists_affineLayer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.slope_eq_at_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slope_eq_at_bdry

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.layersClose_of_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms layersClose_of_overlap

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.full_data_of_overlapping_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_data_of_overlapping_patches

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.full_data_eq_of_overlapping_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_data_eq_of_overlapping_patches

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerFullData3D.affineLayerClass_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affineLayerClass_witness
