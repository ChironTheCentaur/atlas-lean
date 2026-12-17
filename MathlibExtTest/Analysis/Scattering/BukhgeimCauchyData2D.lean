/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

/-!
# Equal Exterior Data Determine a `C¹` Contrast in 2D: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCauchyData2D

open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_comp_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_comp_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_comp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_comp_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_eq_zero_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_laplacian_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_laplacian_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_laplacian_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_laplacian_subset

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.contDiff_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.contDiff_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.hasCompactSupport_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.hasCompactSupport_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.moll_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_laplacian_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tsupport_laplacian_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_moll_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_moll_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.contDiff_moll_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.contDiff_moll_top

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_laplacian_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.continuous_laplacian_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_moll_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.laplacian_moll_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exists_bound_laplacian_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exists_bound_laplacian_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exists_bound_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exists_bound_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.lintegral_enorm_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.lintegral_enorm_moll

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isSchurKernel_mollKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isSchurKernel_mollKer

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_mollify

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_moll_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_moll_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.mollify_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.mollify_eq_convolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.mollify_eq_convolution

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_norm_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_norm_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_mollify_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_mollify_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_integral_mul_le_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.norm_integral_mul_le_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tendsto_integral_mul_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tendsto_integral_mul_mollify

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tendsto_integral_mul_mollifyD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.tendsto_integral_mul_mollifyD

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_mul_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_mul_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_mul_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integrable_mul_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.IsTest.exists_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.IsTest.exists_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.IsTest.exists_bound_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.IsTest.exists_bound_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_alessG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.memLp_alessG

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_sub_mul_laplacian_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_sub_mul_laplacian_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.alessG_eq_zero_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.alessG_eq_zero_off

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isTest_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isTest_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_mul_mollify_alessG_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_mul_mollify_alessG_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_sub_mul_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_sub_mul_mul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exteriorDataSubset_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.exteriorDataSubset_self

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_of_isC1c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_of_isC1c

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorDataSubset_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorDataSubset_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorDataSubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorDataSubset

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_μD_eq_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.integral_μD_eq_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isWeakSol_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isWeakSol_restrict

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_helmholtzPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isBddPot_helmholtzPot

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.cutPot_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.cutPot_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.lipschitzWith_helmholtzPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.lipschitzWith_helmholtzPot

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isLipc_cutPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isLipc_cutPot

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorData_helmholtz_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorData_helmholtz_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isC1c_cutPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.isC1c_cutPot

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorData_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D.eq_of_exteriorData_helmholtz

end MathlibExtTest.Analysis.Scattering.BukhgeimCauchyData2D
