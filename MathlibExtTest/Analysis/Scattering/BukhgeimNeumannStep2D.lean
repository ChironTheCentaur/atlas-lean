/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

/-!
# One Neumann step: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimNeumannStep2D

open MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.discVol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.discVol_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ofReal_discVol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ofReal_discVol

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cauchySup_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cauchySup_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.norm_kernelApply_le_of_ae_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.norm_kernelApply_le_of_ae_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_le_of_bound_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_le_of_bound_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.integral_dz_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.integral_dz_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.integral_mul_dz_eq_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.integral_mul_dz_eq_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.tsupport_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.tsupport_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.hasCompactSupport_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.hasCompactSupport_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.dz_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.dz_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.aestronglyMeasurable_of_restrict_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.aestronglyMeasurable_of_restrict_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.notMem_disc_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.notMem_disc_lt

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.exists_bound_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.exists_bound_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.isDzSob_cutCauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.isDzSob_cutCauchy

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cutDerivConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cutDerivConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_cutCauchy_deriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_cutCauchy_deriv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ae_norm_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ae_norm_step_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.eLpNorm_step_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.supConst_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.supConst_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cutDerivConst_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.cutDerivConst_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ae_norm_step_le_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D.ae_norm_step_le_mul

end MathlibExtTest.Analysis.Scattering.BukhgeimNeumannStep2D
