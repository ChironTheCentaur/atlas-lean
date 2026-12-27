/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D

/-!
# Biharmonic plate inverse scattering in `ℝ³`: API & axiom checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BiharmonicPlateTomography3D

open MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.fourier_biharmonic_symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_biharmonic_symbol

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bihSymbol_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bihSymbol_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.helmholtz_comp_yukawa_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_comp_yukawa_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.yukawa_comp_helmholtz_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_comp_helmholtz_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.contDiff_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.helmholtz_comp_yukawa_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_comp_yukawa_fun

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.yukawa_comp_helmholtz_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa_comp_helmholtz_fun

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.dampedGreen3D_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedGreen3D_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.measurable_yukawaGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_yukawaGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.measurable_bihGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_bihGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_yukawaGreen3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_yukawaGreen3D_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bihGreen3D_distributional_fundamental_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bihGreen3D_distributional_fundamental_solution

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bihGreen3D_eq_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bihGreen3D_eq_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bihGreen3D_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bihGreen3D_zero

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_bihGreen3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bihGreen3D_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.tendsto_bihGreen3D_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bihGreen3D_zero

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.cdotND_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotND_negVec

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.cgoPlaneWaveND_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWaveND_negVec

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.contDiff_cgoPlaneWaveND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cgoPlaneWaveND

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.biharmonic_cgoPlaneWaveND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biharmonic_cgoPlaneWaveND

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.biharmonic_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms biharmonic_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.cgo_pair_biharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_pair_biharmonic

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.integral_exp_inner_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_exp_inner_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bornCGOData_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornCGOData_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.tendsto_farFieldRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farFieldRate

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_farKernel_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farKernel_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.integrable_mul_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.integrable_bihGreen_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_bihGreen_mul

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.integrable_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.tendsto_scatteredField_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_scatteredField_farField

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bornFarField_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.exists_ewald_directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ewald_directions

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.fourier_eq_of_bornFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_bornFarField

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_fourier_sub_le_of_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le_of_noisy

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.contrast_ae_eq_of_bornFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_ae_eq_of_bornFarField

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.lsRatio_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsRatio_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_scatteredField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteredField_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.scatteredField_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredField_sub

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.bihLS_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bihLS_unique

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_bihLS_sub_planeWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bihLS_sub_planeWave_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.norm_farFieldAmp_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmp_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.BiharmonicPlateTomography3D.ballContrast_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballContrast_witness

end MathlibExtTest.Analysis.Scattering.BiharmonicPlateTomography3D
