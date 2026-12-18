/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence

/-!
# Bukhgeim centre average convergence: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverageConvergence

open MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.integrable_mul_chirp_centred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.integrable_mul_chirp_centred

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.continuous_centreAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.continuous_centreAvg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.centreAvg_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.centreAvg_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.centreAvg_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.centreAvg_sum

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.norm_sq_centreAvg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.norm_sq_centreAvg_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.memLp_two_centreAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.memLp_two_centreAvg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.eLpNorm_two_eq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.eLpNorm_two_eq_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.eLpNorm_two_centreAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.eLpNorm_two_centreAvg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.continuous_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.continuous_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.hasCompactSupport_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.hasCompactSupport_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.integrable_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.integrable_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.memLp_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.memLp_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.conj_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.conj_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.IsTest.mul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.IsTest.mul'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.norm_sub_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.norm_sub_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_integral_norm_sq_centreAvg_tensor_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_integral_norm_sq_centreAvg_tensor_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_eLpNorm_centreAvg_tensor_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_eLpNorm_centreAvg_tensor_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.isTest_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.isTest_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.cutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.cutoff_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.ae_eq_zero_of_memLp_two_of_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.ae_eq_zero_of_memLp_two_of_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.dense_span_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.dense_span_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.exists_tensorSum_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.exists_tensorSum_approx

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_eLpNorm_centreAvg_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence.tendsto_eLpNorm_centreAvg_sub

end MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverageConvergence
