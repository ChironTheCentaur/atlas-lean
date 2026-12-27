/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D

/-!
# Paraxial Fresnel beam tomography: axiom checks

Confirms every theorem of `MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D` depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ParaxialFresnelBeamTomography3D

open MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.norm_fresnelPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fresnelPhase

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelPhase_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelPhase_add

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelPhase_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelPhase_zero

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.hasTemperateGrowth_fresnelPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasTemperateGrowth_fresnelPhase

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.hasDerivAt_fresnelPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_fresnelPhase

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelS_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelS_apply

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelS_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelS_add

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelS_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelS_zero

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.hasTemperateGrowth_fresnelSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasTemperateGrowth_fresnelSq

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelSq_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelSq_apply

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.laplacian_fresnelS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_fresnelS

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.hasDerivAt_fresnelS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_fresnelS

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.paraxial_free_fresnelS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paraxial_free_fresnelS

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.eq_fresnelPhase_of_paraxial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_fresnelPhase_of_paraxial

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsUnimodular.conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsUnimodular.conj

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsUnimodular.conj_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsUnimodular.conj_mul

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.memLp_unimodular_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_unimodular_mul

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.mulL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulL2_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.mulL2_mulL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulL2_mulL2

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.mulL2_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulL2_one

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.continuous_fresnelPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fresnelPhase

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.isUnimodular_fresnelPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnimodular_fresnelPhase

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier_fresnelL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_fresnelL2

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier_fresnelL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_fresnelL2_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelL2_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelL2_add

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelL2_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelL2_zero

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelL2_neg_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelL2_neg_apply

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.norm_fresnelL2_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fresnelL2_sub

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelL2_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelL2_toLp

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier_laplacian_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_laplacian_apply

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.exists_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.exists_compact

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.integrable_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.integrable_slice

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.continuous_sliceSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.continuous_sliceSpec

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.sliceSpec_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.sliceSpec_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.integrable_sliceSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.integrable_sliceSpec

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_source

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fresnelPhase_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fresnelPhase_tilt

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.bornSpec_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornSpec_eq

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.IsSlabContrast.continuous_bornKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSlabContrast.continuous_bornKernel

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.bornSpec_paraxial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornSpec_paraxial

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.bornSpec_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornSpec_exit

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.paraboloid_tiltFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paraboloid_tiltFor

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier3_eq_backprop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier3_eq_backprop

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.fourier_sub_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_apply

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.eq_zero_of_fourier_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_fourier_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.eq_of_bornSpec_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_bornSpec_eq

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.norm_paraboloidRecon_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_paraboloidRecon_sub

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.paraboloidRecon_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paraboloidRecon_stable

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.paraboloidRecon_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paraboloidRecon_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.isUnimodular_phaseScreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnimodular_phaseScreen

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.multiSlice_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiSlice_cons

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.norm_multiSlice_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_multiSlice_sub

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.bornMultiSlice_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornMultiSlice_eq

/--
info: 'MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D.paraxialFresnelBeamTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paraxialFresnelBeamTomography3D

end MathlibExtTest.Analysis.Scattering.ParaxialFresnelBeamTomography3D
