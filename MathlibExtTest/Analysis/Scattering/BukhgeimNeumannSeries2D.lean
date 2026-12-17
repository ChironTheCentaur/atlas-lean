/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

/-!
# The bounded-contrast Neumann series: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimNeumannSeries2D

open MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_le_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_le_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_le_of_ae_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_le_of_ae_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.measurable_innerMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.measurable_innerMult

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_innerMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_innerMult

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_innerMult_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_innerMult_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.measurable_outerMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.measurable_outerMult

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_outerMult_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_outerMult_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.qLp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.qLp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_qLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_qLp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.kernelApply_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.kernelApply_congr

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannOp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannOp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannInit_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannInit_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.stepConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.stepConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_innerMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_innerMul_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannInit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannInit_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannInit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannInit_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.initSup_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.initSup_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_iterate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_iterate_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_iterate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_iterate_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.summable_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.summable_iterate

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannSol_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannSol_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.ae_norm_neumannSol_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.sobConst_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.sobConst_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.norm_neumannSol_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.small_of_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.small_of_threshold

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannSol_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D.neumannSol_spec

end MathlibExtTest.Analysis.Scattering.BukhgeimNeumannSeries2D
