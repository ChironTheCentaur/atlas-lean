/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedHighLambdaCore

open StatMech.Ising.Criticality.Bootstrap3D

#check @iteratedDeriv_radialLogFactor_eq_rec
#check @iteratedDeriv_radialPow_eq_rec
#check @radialPowDerivRec_eq_coeff
#check @casimirTransverseTaylor_add
#check @casimirTransverseTaylor_smul
#check @pmBlockTaylor_eq_pmTransverse
#check @rpBlockTaylor_eq_rpTransverse
#check @eqBlockTaylor_eq_highOrder
#check @crossingDeriv_eq_mixedVec3
#check @nCompL_3
#check @nCompL_5
#check @nCompL_7
#check @nCompL_15
#check @derivKeysEven_length_eq_odd
#check @mixedIdentityVecL_3_eq
#check @one_le_eqLevelSum_zero
#check @MixedEvenBlockDataL.pair_nonneg_of_trunc
#check @MixedOddBlockDataL.pair_nonneg_of_trunc
#check @MixedCorrelator3DSolutionL.exclusion
#check @not_isingMixedL_on_rect

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.iteratedDeriv_radialPow_eq_rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iteratedDeriv_radialPow_eq_rec

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.pmBlockTaylor_eq_pmTransverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pmBlockTaylor_eq_pmTransverse

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.rpBlockTaylor_eq_rpTransverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpBlockTaylor_eq_rpTransverse

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.eqBlockTaylor_eq_highOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqBlockTaylor_eq_highOrder

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedEvenBlockDataL.pair_nonneg_of_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MixedEvenBlockDataL.pair_nonneg_of_trunc

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.MixedOddBlockDataL.pair_nonneg_of_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MixedOddBlockDataL.pair_nonneg_of_trunc

/--
info: 'StatMech.Ising.Criticality.Bootstrap3D.not_isingMixedL_on_rect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isingMixedL_on_rect
