/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D

/-!
# Bukhgeim Centre Average 2D: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverage2D

open MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.chirp_sub_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.chirp_sub_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.bukhgeimMoment_eq_twisted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.bukhgeimMoment_eq_twisted

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.norm_bukhgeimMoment_eq_twisted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.norm_bukhgeimMoment_eq_twisted

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.continuous_chirp_centred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.continuous_chirp_centred

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.continuous_bukhgeimMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.continuous_bukhgeimMoment

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.norm_centreAvg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.norm_centreAvg_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.centreAvg_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.centreAvg_tensor

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.integral_mul_bukhgeimMoment_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.integral_mul_bukhgeimMoment_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_integral_mul_bukhgeimMoment_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_integral_mul_bukhgeimMoment_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.integrableOn_closedBall_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.integrableOn_closedBall_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.tensor_eq_zero_of_notMem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.tensor_eq_zero_of_notMem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_setIntegral_norm_bukhgeimMoment_isLittleO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_setIntegral_norm_bukhgeimMoment_isLittleO

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.le_sq_div_add_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.le_sq_div_add_half

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_setIntegral_sq_bukhgeimMoment_isLittleO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_setIntegral_sq_bukhgeimMoment_isLittleO

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_remainder_sq_isLittleO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D.ae_eq_zero_of_remainder_sq_isLittleO

end MathlibExtTest.Analysis.Scattering.BukhgeimCentreAverage2D
