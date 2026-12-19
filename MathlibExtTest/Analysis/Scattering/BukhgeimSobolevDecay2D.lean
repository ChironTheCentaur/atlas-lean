/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

/-!
# Bukhgeim decay for Sobolev data: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimSobolevDecay2D

open MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.norm_cauchyConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.norm_cauchyConv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.measurable_cauchyConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.measurable_cauchyConv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrableOn_cauchyConv_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrableOn_cauchyConv_ball

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.locallyIntegrable_cauchyConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.locallyIntegrable_cauchyConv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.wholeCauchy_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.wholeCauchy_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.contDiff_wholeCauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.contDiff_wholeCauchy

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.dbar_wholeCauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.dbar_wholeCauchy

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.weak_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.weak_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_f' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_f

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.cauchyT_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.cauchyT_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrable_of_eq_zero_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrable_of_eq_zero_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_of_bound_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_of_bound_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_f_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.memLp_f_all

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.integrable_f' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.integrable_f

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.integrable_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.integrable_g

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrable_mul_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integrable_mul_of_compact

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_bound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_bound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.mul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDbarSob.mul_left

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_ae_eq_dbarInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_ae_eq_dbarInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_add_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_add_ae

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.cauchyT_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.contDiff_ibpP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.contDiff_ibpP

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.phase_mul_eq_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.phase_mul_eq_weak

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_cauchyT_phase_le_explicit_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_cauchyT_phase_le_explicit_weak

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.sobConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.sobConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_cauchyT_phase_le_of_isDbarSob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_cauchyT_phase_le_of_isDbarSob

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_eLpNorm_cauchyT_phase_le_of_isDbarSob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_eLpNorm_cauchyT_phase_le_of_isDbarSob

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.dz_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.dz_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDzSob.conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.IsDzSob.conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_conjCauchyT_phase_le_of_isDzSob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.eLpNorm_conjCauchyT_phase_le_of_isDzSob

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_eLpNorm_conjCauchyT_phase_le_of_isDzSob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.exists_eLpNorm_conjCauchyT_phase_le_of_isDzSob

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.norm_dInv_phase_le_of_isDzSob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.norm_dInv_phase_le_of_isDzSob

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integral_mul_dbar_eq_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.integral_mul_dbar_eq_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDbarSob_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDbarSob_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_two_of_memLp_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.memLp_two_of_memLp_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDzSob_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDzSob_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDbarSob_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D.isDbarSob_of_memLp

end MathlibExtTest.Analysis.Scattering.BukhgeimSobolevDecay2D
