/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D

/-!
# Axiom-Hygiene Tests for `CompressibleFlowDopplerConvectedHelmholtz3D`

Verifies that every theorem of the convected Helmholtz (compressible-flow Doppler) module — the
time-domain sign pin, the Prandtl–Glauert/phase-gauge symbol identity, the plane-wave Helmholtz
equivalence, the exact skewed Ewald transfer region, and first-Born recovery, uniqueness and
stability — depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D

open MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgBeta_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgBeta_pos

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgBeta_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgBeta_sq

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgBeta_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgBeta_le_one

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgBeta_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgBeta_zero

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.norm_pgA_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_pgA_sq

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgA_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgA_sub

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgAinv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgAinv_sub

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgA_pgAinv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgA_pgAinv

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgAinv_pgA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgAinv_pgA

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgT_pgTinv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgT_pgTinv

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgTinv_pgT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgTinv_pgT

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.pgT_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pgT_sub

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.dispersion_eq_pgT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispersion_eq_pgT

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.dispersion_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispersion_eq_zero_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.abs_inner_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_inner_lt_one

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.dispersion_dopplerVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispersion_dopplerVec

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.mem_skewedEwald_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_skewedEwald_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.mem_transfers_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mem_transfers_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.closedBall_subset_skewedEwald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closedBall_subset_skewedEwald

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.skewedEwald_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms skewedEwald_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.skewedEwald_zero_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms skewedEwald_zero_flow

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convBornAmp_zero_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convBornAmp_zero_flow

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.dispersion_zero_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispersion_zero_flow

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convBornAmp_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convBornAmp_recovers

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.fourier_eq_of_convBornAmp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_eq_of_convBornAmp_eq

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.eq_of_convBornAmp_eq_of_bandlimited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_of_convBornAmp_eq_of_bandlimited

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.eq_of_convBornAmp_eq_highFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_of_convBornAmp_eq_highFreq

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.norm_fourier_sub_le_of_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fourier_sub_le_of_data

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.bandRegion_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bandRegion_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.volume_bandRegion_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms volume_bandRegion_lt_top

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.norm_sub_le_of_data_bandlimited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sub_le_of_data_bandlimited

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convDPlus_eq_convD_neg_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convDPlus_eq_convD_neg_k

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOpPlus_eq_convOp_neg_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOpPlus_eq_convOp_neg_k

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convDPlus_eq_neg_convD_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convDPlus_eq_neg_convD_neg

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOpPlus_eq_convOp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOpPlus_eq_convOp_neg

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.hasFDerivAt_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasFDerivAt_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.fderiv_planeWave_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_planeWave_apply

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.fderiv_const_mul_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_const_mul_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convD_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convD_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convD_convD_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convD_convD_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.sum_inner_single_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_inner_single_sq

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.lap_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lap_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOp_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOp_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.helmOp_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms helmOp_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.planeWave_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms planeWave_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOp_planeWave_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOp_planeWave_eq_zero_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOp_planeWave_eq_zero_iff_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOp_planeWave_eq_zero_iff_helmholtz

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.convOp_planeWave_contrast_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convOp_planeWave_contrast_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.matDeriv_timeHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms matDeriv_timeHarmonic

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.differentiableAt_convD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiableAt_convD

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.matDeriv_matDeriv_timeHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms matDeriv_matDeriv_timeHarmonic

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.lap_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lap_const_mul

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.timeHarmonic_waveOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms timeHarmonic_waveOp

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.waveOp_timeHarmonic_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms waveOp_timeHarmonic_eq_zero_iff

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.timeHarmonic_neg_waveOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms timeHarmonic_neg_waveOp

/-- info: 'MathlibExt.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D.compressibleFlowDopplerConvectedHelmholtz3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms compressibleFlowDopplerConvectedHelmholtz3D

end MathlibExtTest.Analysis.Scattering.CompressibleFlowDopplerConvectedHelmholtz3D
