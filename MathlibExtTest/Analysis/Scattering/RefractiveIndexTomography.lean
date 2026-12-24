/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RefractiveIndexTomography

/-!
# Axiom and regression checks for `RefractiveIndexTomography` (AH2)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RefractiveIndexTomography

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.ewaldConst_eq_wavelength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldConst_eq_wavelength

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.norm_physicalFarField_sub_bornFarField_wavelength_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physicalFarField_sub_bornFarField_wavelength_le

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_born_branch_elem_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_born_branch_elem_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_voxel_wavelength_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_voxel_wavelength_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_hat_wavelength_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_hat_wavelength_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_full_aperture_elem_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_full_aperture_elem_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_caps_elem_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_caps_elem_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_full_aperture_elem_log_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_full_aperture_elem_log_stability_2D

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.integral_norm_sq_elemRefractiveRecon2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_elemRefractiveRecon2D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_logType_sharp2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_logType_sharp2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.RefractiveIndexTomography.refractive_index_tomography_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refractive_index_tomography_closed_form_capstone
