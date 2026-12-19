/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND

/-!
# Axiom-Hygiene Tests for `LowFreqRayleighResolventAndTimeDelay3DND`

Verifies that every theorem of the low-frequency Rayleigh resolvent and time-delay module (Track Z, rung Z5) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND

open MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.norm_le_of_sub_apply_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_sub_apply_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.isUnit_and_norm_ringInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_ringInverse_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.lowFreqConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowFreqConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.norm_helmholtzVolumeBilin_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.isUnit_and_norm_resolvent_le_of_lowFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_resolvent_le_of_lowFreq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.lowFreqThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowFreqThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.lowFreq_bounds_of_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowFreq_bounds_of_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.planeWaveTotalField3D_lowFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveTotalField3D_lowFreq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.norm_farFieldAmplitude3D_sub_rayleigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_sub_rayleigh_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.norm_farFieldKernel3D_sub_rayleigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldKernel3D_sub_rayleigh_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.farFieldKernel3D_sub_rayleigh_isBigO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldKernel3D_sub_rayleigh_isBigO

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.tendsto_farFieldKernel3D_div_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farFieldKernel3D_div_sq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.σS2_real_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms σS2_real_univ

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.abs_totalCrossSection3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_totalCrossSection3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.rayleighAmpConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleighAmpConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.abs_totalCrossSection3D_sub_rayleigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_totalCrossSection3D_sub_rayleigh_le

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.totalCrossSection3D_sub_rayleigh_isBigO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalCrossSection3D_sub_rayleigh_isBigO

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.norm_scatteringMatrix3D_sub_one_le_lowFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteringMatrix3D_sub_one_le_lowFreq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.scatteringMatrix3D_mem_unitary_lowFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_mem_unitary_lowFreq

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.star_mul_deriv_skewAdjoint_of_eventually_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_mul_deriv_skewAdjoint_of_eventually_unitary

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.isSelfAdjoint_wignerSmithOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_wignerSmithOp

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.deriv_eq_I_smul_mul_wignerSmithOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_eq_I_smul_mul_wignerSmithOp

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.scatteringMatrix3D_wignerSmith_isSelfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_wignerSmith_isSelfAdjoint

/--
info: 'MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND.scatteringMatrix3D_wignerSmith_isSelfAdjoint_lowFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_wignerSmith_isSelfAdjoint_lowFreq

end MathlibExtTest.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND
