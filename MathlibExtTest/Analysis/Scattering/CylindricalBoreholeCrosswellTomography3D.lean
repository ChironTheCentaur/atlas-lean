/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D

/-!
# Cylindrical borehole crosswell tomography in 3D: axiom checks

Checks that every theorem of
`MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D` depends only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D

open MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.mk3_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mk3_zero

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.mk3_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mk3_one

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.mk3_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mk3_two

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.inner_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.perpNorm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpNorm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.perpNorm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpNorm_sq

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.perpNorm_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpNorm_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_wavevector_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_wavevector_sq

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.wavevector_mem_hemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavevector_mem_hemisphere

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.aperture_of_mem_hemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aperture_of_mem_hemisphere

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.wavevector_azimuth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavevector_azimuth

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.mem_hemisphere_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_hemisphere_iff

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.coverage_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coverage_core

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_sq_le_of_mem_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_of_mem_coverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.e0_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms e0_zero

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.inner_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_e0

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e0

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.receiverOf_sub_sourceOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms receiverOf_sub_sourceOf

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.pair_mem_hemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pair_mem_hemisphere

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.mem_coverage_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_coverage_iff

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_le_of_mem_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_mem_coverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.compl_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compl_coverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.perpNorm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perpNorm_smul

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.smul_mem_coverage_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_mem_coverage_iff

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.not_mem_coverage_of_perpNorm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_coverage_of_perpNorm_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_le_of_mem_coverage_of_perpNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_mem_coverage_of_perpNorm_le

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.inner_wavevector_cyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_wavevector_cyl

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.planeWave_vertical_array' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_vertical_array

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.bornData_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornData_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.pair_of_mem_scaledCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pair_of_mem_scaledCoverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.devaneySpectrum_crosswellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devaneySpectrum_crosswellData

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.devaneySpectrum_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devaneySpectrum_congr

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.devaneyRecon_crosswellData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms devaneyRecon_crosswellData

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.eq_of_crosswellData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_crosswellData_eq

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.isClosed_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_coverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.measurableSet_scaledCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_scaledCoverage

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.scaledCoverage_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scaledCoverage_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.volume_scaledCoverage_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_scaledCoverage_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.norm_devaneyRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_devaneyRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.exists_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invisible

/--
info: 'MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D.cylindricalBoreholeCrosswellTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cylindricalBoreholeCrosswellTomography3D

end MathlibExtTest.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D
