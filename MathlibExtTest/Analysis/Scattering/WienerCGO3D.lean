/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WienerCGO3D

/-!
# Axiom Verification for `WienerCGO3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.one_le_ofReal_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.one_le_ofReal_wt

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.eNorm_le_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.eNorm_le_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.tsum_eNorm_le_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.tsum_eNorm_le_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.summable_norm_of_wn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.summable_norm_of_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.norm_le_of_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.norm_le_of_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.wn_conv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.wn_conv_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.wn_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.wn_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.exists_solution

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.summable_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.summable_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.lat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.lat_add

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.ser_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.ser_conv

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.hasFDerivAt_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.hasFDerivAt_ex

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.dex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.dex_apply

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.norm_dex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.norm_dex_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.hasFDerivAt_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.hasFDerivAt_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.fderiv_ser_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.fderiv_ser_apply

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.norm_dco_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.norm_dco_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.continuous_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.continuous_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.contDiff_one_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.contDiff_one_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.contDiff_two_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.contDiff_two_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.wt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.wt_eq

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.one_le_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.one_le_w1

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.abs_lat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.abs_lat_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.norm_lat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.norm_lat_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.summable_of_wn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.summable_of_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.w1_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.w1_pos

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.summable_w1_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.summable_w1_inv_sq

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.summable_real_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.summable_real_conv

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.hasSum_unshift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.hasSum_unshift

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.le_norm_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.le_norm_sym

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.inner_single'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.inner_single'

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.sum_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.sum_sym

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.op_ser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.op_ser

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGO3D.exists_cgo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGO3D.exists_cgo
