/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

/-!
# Bukhgeim Remainder Decay in Two Dimensions: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimRemainderDecay2D

open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_sq_le_of_row_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_sq_le_of_row_col

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_kernelApply_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_kernelApply_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_radial_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_radial_one

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.radial_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.radial_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integral_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integral_radial

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_radial

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.radialConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.radialConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_radial

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dz_eq_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dz_eq_deriv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_comp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_conj_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_conj_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bukhgeimPhase_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bukhgeimPhase_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_bukhgeimPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_bukhgeimPhase

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_bukhgeimPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_bukhgeimPhase

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bracketC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bracketC_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bracketC_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.bracketC_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.differentiable_bracketC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.differentiable_bracketC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_bracketC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_bracketC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.differentiableAt_regInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.differentiableAt_regInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_regInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.dbar_regInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_regInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_regInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.ennreal_le_of_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.ennreal_le_of_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_const_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_const_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_le_of_radial

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.enorm_cauchyKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.enorm_cauchyKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_cauchyKernel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.integrable_cauchyKernel_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_sq_cauchyT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_sq_cauchyT_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.aestronglyMeasurable_cauchyT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.aestronglyMeasurable_cauchyT

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_cauchyKernel_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.lintegral_cauchyKernel_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.regInv_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.regInv_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.phase_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.phase_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyKernel_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyKernel_swap

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyT_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyT_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_ibpH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.contDiff_ibpH

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.tsupport_ibpH_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.tsupport_ibpH_subset

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.hasCompactSupport_ibpH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.hasCompactSupport_ibpH

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_bracketC_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_bracketC_inv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_regInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_regInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_dbar_regInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_dbar_regInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_concTerm_le_const

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_bracketC_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_bracketC_inv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_concTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_concTerm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_derivTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.continuous_derivTerm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_derivTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_derivTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_ibpH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_ibpH_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_cinv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.norm_cinv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cmul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cmul_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyT_phase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.cauchyT_phase_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_phase_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.eLpNorm_cauchyT_phase_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_eLpNorm_cauchyT_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_eLpNorm_cauchyT_phase_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.conjCauchyKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.conjCauchyKernel_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.kernelApply_conjCauchyKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.kernelApply_conjCauchyKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_eLpNorm_conjCauchyT_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_eLpNorm_conjCauchyT_phase_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_norm_twistedDbarInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_norm_twistedDbarInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_norm_dInv_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D.exists_norm_dInv_phase_le

end MathlibExtTest.Analysis.Scattering.BukhgeimRemainderDecay2D
