/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D

/-!
# Third-Harmonic Generation Cubic Optical Tomography: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D

open MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.boundedOn_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedOn_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.BoundedOn.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BoundedOn.add

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.BoundedOn.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BoundedOn.sub

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.integrable_thgMixed_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_thgMixed_integrand

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgData_eq_thgMixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgData_eq_thgMixed

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgMixed_comm₁₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgMixed_comm₁₂

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgMixed_comm₂₃' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgMixed_comm₂₃

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgData_three_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgData_three_wave

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.deriv_cubic_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_cubic_at_zero

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgData_mixed_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgData_mixed_deriv

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgMixed_eq_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgMixed_eq_polarization

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.lippmannSchwinger_superposition₃' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lippmannSchwinger_superposition₃

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.lippmannSchwinger_superposition₃_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lippmannSchwinger_superposition₃_unique

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgMixed_planeWave_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgMixed_planeWave_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.exists_unit_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_triFreqTransfer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_triFreqTransfer_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.exists_triFreqTransfer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_triFreqTransfer_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.triFreqCoverage_eq_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triFreqCoverage_eq_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgEwaldSlice_eq_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgEwaldSlice_eq_sphere

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_mul₃_add_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul₃_add_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_thgMixed_totalField_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_thgMixed_totalField_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_thgMixed_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_thgMixed_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_sub_sub_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_sub_add_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_fourier_sub_le_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_polarization

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_thgEstimator_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_thgEstimator_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_thgEstimator_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_thgEstimator_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.norm_thgEstimator_totalField_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_thgEstimator_totalField_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.fourier_indicator_eq_of_thgData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_indicator_eq_of_thgData_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.integrableOn_of_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.indicator_ae_eq_of_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.eq_of_thgData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_thgData_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.cubeField_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeField_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgField_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgField_distributional

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thgField_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thgField_exterior

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.tendsto_thgField_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_thgField_farField

/--
info: 'MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D.thg_cubic_optical_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms thg_cubic_optical_tomography_capstone

end MathlibExtTest.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D
