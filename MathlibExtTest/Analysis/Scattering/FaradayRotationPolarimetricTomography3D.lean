/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D`
-/

open MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasDerivAt_circPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_circPhase

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasDerivAt_circField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_circField

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.norm_mul_exp_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul_exp_real

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.conj_exp_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_exp_real

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesL_propagate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesL_propagate

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesI_propagate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesI_propagate

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesV_propagate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesV_propagate

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokes_common_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokes_common_phase

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesL_linPol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesL_linPol

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesI_linPol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesI_linPol

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesV_linPol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesV_linPol

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.circPhase_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circPhase_sub

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesLPath_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesLPath_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesL_linPol_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesL_linPol_path

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesI_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesI_path

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesV_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesV_path

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasDerivAt_stokesLPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_stokesLPath

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasDerivAt_stokesQ_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_stokesQ_path

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasDerivAt_stokesU_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_stokesU_path

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokes_path_indep_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokes_path_indep_index

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.circPhase_index_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circPhase_index_shift

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.dualCircular_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualCircular_recover

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExpDet_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExpDet_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExp_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExp_recover

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExp_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExp_unique

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExp_single_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExp_single_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExp_stability_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExp_stability_X

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.twoExp_stability_Y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoExp_stability_Y

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.nondispersive_faraday_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nondispersive_faraday_unique

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.coldPlasma_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coldPlasma_unique

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesData_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesData_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesData_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesData_unique

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesData_threshold_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesData_threshold_sharp

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.stokesL_linPol_path_eq_stokesData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stokesL_linPol_path_eq_stokesData

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.isometry_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isometry_ray

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasCompactSupport_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_ray

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.integrable_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_ray

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.rotMeasure_eq_lrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotMeasure_eq_lrt

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.circExcessPhase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circExcessPhase_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.dualCircular_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualCircular_line

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.dualFrequency_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualFrequency_line

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.colDensity_eq_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms colDensity_eq_xray

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.ne_eq_of_colDensity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ne_eq_of_colDensity_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.hasCompactSupport_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.integral_fderiv_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_ray

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.inner_gradient_eq_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_gradient_eq_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.lrt_add_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lrt_add_gradient

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.exists_ne_lrt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_lrt_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.fourier_inner_eq_of_lrt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_inner_eq_of_lrt_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaradayRotationPolarimetricTomography3D.faradayRotationPolarimetricTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faradayRotationPolarimetricTomography3D
