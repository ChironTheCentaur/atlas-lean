/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D

/-!
# Backscattering Born Approximation 3D: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D` and
confirms each depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BackscatteringBornApproximation3D

open MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_momentumTransfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_momentumTransfer

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_fourierFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_fourierFrequency

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_unitE0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unitE0

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatterDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_smul_backscatterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_backscatterDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.measurable_backscatterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_backscatterDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_transfer_backscatterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_transfer_backscatterDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatter_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatter_transfer

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatterTransfers_fixed_eq_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatterTransfers_fixed_eq_sphere

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatterTransfers_eq_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatterTransfers_eq_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_fourierFrequency_backscatterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_fourierFrequency_backscatterDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.farFieldAmplitude3D_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_weight_eq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_weight_eq_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.volume_lt_top_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_lt_top_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatterBorn_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatterBorn_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatterField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatterField_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatterData_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatterData_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.msConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatterData_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatterData_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.measurable_backscatterToFourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_backscatterToFourier

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.norm_backscatterToFourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_backscatterToFourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_recon_sub_spectralProj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_recon_sub_spectralProj_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_noisy_L2_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_noisy_L2_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.backscatter_noisy_L2_holder_stability_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_noisy_L2_holder_stability_split

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.eq_of_backscatterBorn_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_backscatterBorn_eq

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringBornApproximation3D.exists_smooth_backscatter_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_backscatter_witness

end MathlibExtTest.Analysis.Scattering.BackscatteringBornApproximation3D
