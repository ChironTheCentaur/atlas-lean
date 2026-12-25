/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabEnergy3D

open MathlibExt.Analysis.Scattering.W12StabEnergy3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.energyK_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energyK_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_S_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_S_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_habH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_habH_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.habG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habG_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.exp_neg_le_habG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_le_habG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_habG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_habH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habH

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_testG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_testG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_dA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_dA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_wSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_wSq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_testDG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_testDG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_testG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_testG_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.testG_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms testG_out

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.dA_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dA_out

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.testDG_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms testDG_out

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.norm_testDG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_testDG_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.memLp_dA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memLp_dA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_dA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_dA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.memLp_testDG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memLp_testDG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_testDG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_testDG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.memLp_testG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memLp_testG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_testG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_testG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.hasWeakGrad_testG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_testG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_wSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_wSq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_wSq_mul_testG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_wSq_mul_testG

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_inner_testDG_dA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_inner_testDG_dA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.wSq_mul_testG_sub_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_mul_testG_sub_inner

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_habG_mul_sq_dA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habG_mul_sq_dA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.sq_norm_dA_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_dA_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.sq_norm_dA_le_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_dA_le_pairing

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.wLow_add_wHigh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wLow_add_wHigh

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_wLow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_wLow_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_wLow_le_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_wLow_le_abs

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_wHigh_le_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_wHigh_le_abs

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_wLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_wLow

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.measurable_wHigh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_wHigh

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_wLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_wLow

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integrable_wHigh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_wHigh

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.sq_wLow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sq_wLow_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.memLp_wLow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memLp_wLow

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integral_sq_wLow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_wLow_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.abs_integral_wHigh_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_wHigh_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabEnergy3D.integral_mul_eq_wLow_add_wHigh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_eq_wLow_add_wHigh
