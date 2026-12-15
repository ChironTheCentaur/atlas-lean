/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND

/-!
# Prony super-resolution of point scatterers: API and soundness checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND

open MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.moment_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_sub

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.eq_zero_of_moment_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_moment_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.eq_of_moment_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_moment_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.moment_sum_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_sum_single

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.card_support_sum_single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_support_sum_single_le

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.exists_ne_of_moment_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_of_moment_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.moment_eq_powSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moment_eq_powSum

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.hankel_powSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_powSum

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.det_hankel_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_hankel_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.nodePoly_monic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nodePoly_monic

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.natDegree_nodePoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms natDegree_nodePoly

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.nodePoly_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nodePoly_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.nodeCoeff_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nodeCoeff_relation

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.hankel_mulVec_nodeCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_mulVec_nodeCoeff

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.pronyCoeffs_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pronyCoeffs_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.pronyPoly_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pronyPoly_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.recoveredNodes_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recoveredNodes_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.pronyCoeffs_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pronyCoeffs_congr

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.recoveredNodes_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recoveredNodes_congr

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.ampAt_powSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampAt_powSum

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.ampAt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampAt_eq

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.coeffL1_C_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffL1_C_mul

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.coeffL1_X_sub_C_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffL1_X_sub_C_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.coeffL1_prod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffL1_prod_le

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.coeffL1_basis_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffL1_basis_le

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.norm_ampAt_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampAt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.lagrangeConst_le_of_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagrangeConst_le_of_sep

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.arg_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arg_phase

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.phase_injOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_injOn

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.norm_phase_sub_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase_sub_ge

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.fourierData_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierData_line

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.node_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms node_injective

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.lineSamples_fourierData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineSamples_fourierData

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.recNodes_fourierData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recNodes_fourierData

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.ampAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampAt_line

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.scatterers_recovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatterers_recovered

/--
info: 'MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND.norm_amp_noisy_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_amp_noisy_sub_le

end MathlibExtTest.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND
