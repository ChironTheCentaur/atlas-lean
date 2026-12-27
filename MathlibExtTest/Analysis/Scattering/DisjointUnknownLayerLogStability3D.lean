/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D

/-! Axiom checks for `DisjointUnknownLayerLogStability3D` (AH106a, fifth rung). -/

open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.gradVec_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_contDiff

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.laplacian_eq_sum_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_eq_sum_grad

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.integral_mul_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_mul_grad

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.integral_sq_le_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sq_le_grad

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.h1_le_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1_le_laplacian

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.exists_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_source

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.hasCompactSupport_of_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasCompactSupport_of_ball

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.laplacian_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_eq_zero_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.continuous_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_laplacian

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.ZeroTraceIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZeroTraceIn

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.bilin_eq_neg_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_eq_neg_laplacian

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms crossing

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.front_of_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms front_of_frame

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.frame_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms frame_small

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.bilin_one_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_one_lin

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.bilin_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_layer

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.grad_sub_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_sub_cut

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.cut_mem_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cut_mem_H10

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.jump_mul_probe_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jump_mul_probe_le

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.eq_of_deriv_eq_zero_on_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_of_deriv_eq_zero_on_Icc

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.clm_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms clm_apply_eq_sum

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.h10_ibp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h10_ibp

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.exists_flux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_flux

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.ae_supNorm3_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ae_supNorm3_lt

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.grad_eq_zero_of_pairing_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_eq_zero_of_pairing_eq

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.probeCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms probeCond

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.continuous_probeCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_probeCond

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.probeCond_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms probeCond_bnd

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.probeCond_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms probeCond_layer

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.one_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_bnd

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.probeGap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms probeGap

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.exists_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_probe

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.IsRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsRate

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.IsRate.rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsRate.rpow

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.IsRate.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsRate.const_mul

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.IsRate.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsRate.add

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.exists_ne_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_ne_bdry

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.boxNorm_le_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxNorm_le_laplacian

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.fluxDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fluxDiff

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.fluxDiff_sub_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fluxDiff_sub_mem

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.bilin_fluxDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_fluxDiff

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.fluxDiff_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fluxDiff_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.norm_fluxDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fluxDiff_le

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.fluxDiff_zeroTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fluxDiff_zeroTrace

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.vanishesOffPatch_of_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesOffPatch_of_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.layer_constant_abs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms layer_constant_abs_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.localDtNClose_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms localDtNClose_le

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.disjoint_unknown_layer_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_unknown_layer_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.disjoint_discs_unknown_layer_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_discs_unknown_layer_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.disjoint_unknown_layer_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_unknown_layer_eq_3D
