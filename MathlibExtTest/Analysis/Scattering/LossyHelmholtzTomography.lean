/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.LossyHelmholtzTomography

/-!
# Lossy 3D Helmholtz Scattering and Tomography: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.LossyHelmholtzTomography` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.LossyHelmholtzTomography

open MathlibExt.Analysis.Scattering.LossyHelmholtzTomography

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.norm_lossyGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lossyGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyGreen3D_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyGreen3D_zero

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyGreen3D_eq_dampedGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyGreen3D_eq_dampedGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lintegral_eNorm_sq_lossyGreen3D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_lossyGreen3D_ball

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyKernelSq_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyKernelSq_lt

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lintegral_eNorm_sq_lossyGreen3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_lossyGreen3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.norm_lossyVolumeBilin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lossyVolumeBilin_le

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyVolumeBound_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyVolumeBound_lt

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.norm_lossyVolumeRaw_exterior_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lossyVolumeRaw_exterior_le

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyGreen3D_distributional_fundamental_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyGreen3D_distributional_fundamental_solution

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyHelmholtz3DSystem_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyHelmholtz3DSystem_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyHelmholtz3D_inverseBorn_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyHelmholtz3D_inverseBorn_recovers

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossyHelmholtz3D_doublyTruncated_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossyHelmholtz3D_doublyTruncated_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.cHelmholtz_green3D_away_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cHelmholtz_green3D_away_zero

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_helmholtz_green3D_away_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_helmholtz_green3D_away_zero

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.cHelmholtz_volumeRaw_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cHelmholtz_volumeRaw_exterior

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_helmholtz_volumeRaw_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_helmholtz_volumeRaw_exterior

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_helmholtz_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_helmholtz_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_helmholtz_totalWavefield_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_helmholtz_totalWavefield_exterior

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_helmholtz_volumeRaw_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_helmholtz_volumeRaw_distributional

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.planeWavePairing_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWavePairing_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_planeWaveFun_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_planeWaveFun_distributional

/--
info: 'MathlibExt.Analysis.Scattering.LossyHelmholtzTomography.lossy_lippmannSchwinger_distributional_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_lippmannSchwinger_distributional_pde

end MathlibExtTest.Analysis.Scattering.LossyHelmholtzTomography
