/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/-!
# Averaged uniqueness for bounded contrasts in 2D: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimBoundedUniqueness2D

open MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.conjCauchyKernel_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.conjCauchyKernel_swap

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_kernel_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_kernel_prod

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_kernelApply_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_kernelApply_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_re

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_im

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_comp_toC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_comp_toC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_notMem_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.toC_notMem_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.memLp_indicator_toC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.memLp_indicator_toC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.enorm_conj'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.enorm_conj'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.eLpNorm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.eLpNorm_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.eLpNorm_neg_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.eLpNorm_neg_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.measurable_sFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.measurable_sFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_sFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_sFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cauchyT_qLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cauchyT_qLp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.measurable_pFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.measurable_pFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_pFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_pFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_neumannInit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_neumannInit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_neumannInit_eq_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_mul_neumannInit_eq_moment

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_eLpNorm_integral_mul_neumannInit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_eLpNorm_integral_mul_neumannInit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.chirp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.chirp_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.bukhgeimMoment_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.bukhgeimMoment_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_eLpNorm_integral_mul_neumannInit_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_eLpNorm_integral_mul_neumannInit_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.initSup_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.initSup_mono

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.initL2_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.initL2_mono

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_neumannSol_sub_init_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_neumannSol_sub_init_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_integral_mul_lp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_integral_mul_lp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_integral_mul_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_integral_mul_mul_conj_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgoExp_mul_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgoExp_mul_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgoExp_mul_conj_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgoExp_mul_conj_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.bukhgeimPhase_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.bukhgeimPhase_mul_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgo_pair_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgo_pair_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgo_pair_mul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cgo_pair_mul'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.isWeakSol_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.isWeakSol_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.contDiff_cutχ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.contDiff_cutχ

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cutχ_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cutχ_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cutχ_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.cutχ_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_cutχ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_cutχ_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_dz_cutχ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.exists_bound_dz_cutχ

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.isWeakSol_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.isWeakSol_cgo

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_conj'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_conj'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mul_lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mul_lp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mul_conj_lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mul_conj_lp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_mixed

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_pairing

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_pairing_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.norm_pairing_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.aestronglyMeasurable_of_eLpNorm_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.aestronglyMeasurable_of_eLpNorm_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.setIntegral_sq_le_eLpNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.setIntegral_sq_le_eLpNorm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_le_of_forall_le_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integral_le_of_forall_le_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.chirp_eq_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.chirp_eq_phase

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_comp_toC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.integrable_comp_toC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_comp_toC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_comp_toC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_mul_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.tendsto_mul_rpow_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.setIntegral_sq_le_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.setIntegral_sq_le_of_split

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.stepL2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.stepL2_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_exteriorDataSubset_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_exteriorDataSubset_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_exteriorData_helmholtz_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_exteriorData_helmholtz_of_bounded

end MathlibExtTest.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_orthogonal_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D.ae_eq_of_orthogonal_of_bounded
