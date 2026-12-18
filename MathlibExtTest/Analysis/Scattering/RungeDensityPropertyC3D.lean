/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D`

Axiom hygiene checks for the dual Runge density step and the proof of Ramm's Property C
(plane-wave far-field data determines the CGO data, unconditionally) in 3D.
-/

namespace MathlibExtTest.Analysis.Scattering.RungeDensityPropertyC3D

open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.mem_supportedL2_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_supportedL2_toLp

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.supportedOf_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supportedOf_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.indicator_notMem_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_notMem_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_indicator_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_indicator_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.oneX_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneX_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.lintegral_eNorm_sq_helmholtzGreen3D_sub_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_sq_helmholtzGreen3D_sub_le'

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.helmholtzVolumeRaw_norm_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_norm_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.aestronglyMeasurable_helmholtzVolumeRaw_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_helmholtzVolumeRaw_volume

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.norm_cgoPlaneWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWave_le

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.norm_cgoPlaneWave_le_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWave_le_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.aestronglyMeasurable_div_const'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_div_const'

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.contDiff_ofReal_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_ofReal_aux

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.contDiff_inner_const_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_inner_const_aux

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.continuous_cgoPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cgoPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.contDiff_cgoPlaneWave_mul_shiftedMode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cgoPlaneWave_mul_shiftedMode

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.contDiff_cgoPlaneWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cgoPlaneWave

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.eigen_pairing_volumeRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigen_pairing_volumeRaw

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.continuous_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boxToTorus

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.measurable_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_boxToTorus

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.inner_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.coe_measurableEquivPiIoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_measurableEquivPiIoc

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.boxToTorus_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxToTorus_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.map_boxToTorus_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_boxToTorus_eq

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.quasiMeasurePreserving_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasiMeasurePreserving_boxToTorus

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.quasiMeasurePreserving_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasiMeasurePreserving_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_comp_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_boxToTorus

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_comp_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.shiftedMode_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftedMode_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_faddeevTorusOpG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_faddeevTorusOpG

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.lsResolvent_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsResolvent_spec

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.helmholtzVolumeBilin_supportedOf_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeBilin_supportedOf_one

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.helmholtzVolumeBilin_transposeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeBilin_transposeH

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.transposeH_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transposeH_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.helmholtzVolumeRaw_transposeH_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_transposeH_ae

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.farField_transposeH_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_transposeH_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.cgoWaveR_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoWaveR_torusToBox

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.aestronglyMeasurable_indicator_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_indicator_box

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_comp_boxToTorus_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_boxToTorus_restrict

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_mul_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_cgoWaveR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoWaveR

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_cgoWaveR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoWaveR_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_indicator_of_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_indicator_of_restrict

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.rammPropertyC_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rammPropertyC_holds

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.planeWave_farField_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.planeWave_farField_determines_cgo_data_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_determines_cgo_data_uncond

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_cgoPairK_mul_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cgoPairK_mul_contrast

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_farFieldKernel_mul_oneX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_farFieldKernel_mul_oneX

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_cgoPlaneWave_eq_zero_of_volumeRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoPlaneWave_eq_zero_of_volumeRaw

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_cgoTail_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoTail_eq

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_cgoTail_eq_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoTail_eq_torus

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_mul_totalField_mul_cgoWaveR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_totalField_mul_cgoWaveR_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_transposeH_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeH_mul

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.integral_transposeH_mul_bilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_transposeH_mul_bilin

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.mFourier_cgoPairA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourier_cgoPairA

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_cgoPairA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoPairA

/--
info: 'MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D.memLp_cgoPairK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoPairK

end MathlibExtTest.Analysis.Scattering.RungeDensityPropertyC3D
