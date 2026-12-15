/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D

/-!
# Second-Harmonic Generation Quadratic Nonlinear Tomography: API Checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.SecondHarmonicNonlinearTomography3D

open MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.boundedOn_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedOn_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.BoundedOn.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BoundedOn.add

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.integrable_shgMixed_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_shgMixed_integrand

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgData_two_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgData_two_wave

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgData_mixed_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgData_mixed_deriv

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgMixed_eq_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgMixed_eq_polarization

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.lippmannSchwinger_superposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lippmannSchwinger_superposition

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.lippmannSchwinger_superposition_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lippmannSchwinger_superposition_unique

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgMixed_planeWave_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgMixed_planeWave_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.exists_unit_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_sumFreqTransfer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sumFreqTransfer_le

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.exists_sumFreqTransfer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sumFreqTransfer_eq

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.sumFreqCoverage_eq_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumFreqCoverage_eq_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_shgMixed_totalField_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_shgMixed_totalField_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_shgMixed_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_shgMixed_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_fourier_sub_le_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_polarization

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_shgEstimator_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_shgEstimator_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.norm_shgEstimator_totalField_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_shgEstimator_totalField_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.fourier_indicator_eq_of_shgData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_indicator_eq_of_shgData_eq

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.integrableOn_of_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.indicator_ae_eq_of_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.eq_of_shgData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_shgData_eq

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.sqField_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqField_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgField_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgField_distributional

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shgField_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shgField_exterior

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.tendsto_shgField_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_shgField_farField

/--
info: 'MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D.shg_nonlinear_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shg_nonlinear_tomography_capstone

end MathlibExtTest.Analysis.Scattering.SecondHarmonicNonlinearTomography3D
