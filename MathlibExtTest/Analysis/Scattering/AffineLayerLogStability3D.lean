/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AffineLayerLogStability3D

/-! Axiom checks for `AffineLayerLogStability3D` (AH106a, eighth rung). -/

open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.box_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms box_mono

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.μBox3_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms μBox3_mono

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.norm_embH1_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_embH1_mono

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.integral_h1c_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_h1c_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_restrict

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_seq_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_seq_lift

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.harmonic_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms harmonic_restrict

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.liftConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms liftConst

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.norm_lift_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_lift_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.continuous_dtnGap_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_dtnGap_right

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.abs_dtnGap_le_of_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnGap_le_of_limit

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.dtnGap_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dtnGap_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.abs_dtnGap_le_of_smaller_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnGap_le_of_smaller_box

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.iteratedFDeriv_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms iteratedFDeriv_slice

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.norm_iteratedFDeriv_slice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_iteratedFDeriv_slice_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_sobolev_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_sobolev_bound

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ell

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms glue

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.recip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms recip

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.gluePot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluePot

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_ell

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_glue

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_recip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_recip

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.recip_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms recip_eq

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_glueC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_glueC

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_gluePot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_gluePot

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.laplacian_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_glue

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.gluePot_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluePot_eq

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.glue_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms glue_outer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.glue_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms glue_inner

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.laplacian_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_ell

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.gluePot_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluePot_inner

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.gluePot_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluePot_outer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.psiCut_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms psiCut_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.glue_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms glue_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.abs_glue_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_glue_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_out

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_in

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_ev_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_ev_out

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_ev_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_ev_in

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_glue_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_glue_slice

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_extSqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_extSqrt

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.liouvillePotential_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms liouvillePotential_ext

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.ell_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ell_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.AffineAprioriClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineAprioriClass

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.collarWidth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collarWidth

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extCond

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.bigSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bigSide

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extLow

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extHigh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extHigh

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.IsLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsLayer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.slopeConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slopeConst_pos

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.collarWidth_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms collarWidth_pos

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extLow_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extLow_pos

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_isLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_isLayer

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.IsLayer.ell_mem'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsLayer.ell_mem'

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.glue_mem_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms glue_mem_ext

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extSqrt_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extSqrt_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extCond_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extCond_mem

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.extCond_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extCond_eq

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.contDiff_extCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_extCond

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_bound_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_family

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_grad_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_grad_bound

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.exists_aprioriClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_aprioriClass

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.abs_ell_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_ell_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.abs_extCond_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_extCond_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.ext_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ext_gap_le

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.affine_layer_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affine_layer_log_stability_3D

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.eq_of_overlapping_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_of_overlapping_patches

/-- info: 'MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.affineAprioriClass_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affineAprioriClass_witness
