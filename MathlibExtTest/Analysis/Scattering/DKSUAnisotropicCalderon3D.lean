/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

/-!
# Tests and axiom guards for `DKSUAnisotropicCalderon3D` (AH34)

Verifies that every headline theorem in `DKSUAnisotropicCalderon3D` depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

#check @dksu_curved_anisotropic_calderon_3D_capstone
#check @dksu_curved_anisotropic_calderon_3D_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.divAnisoOpND_cta_unit_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpND_cta_unit_eq

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_liouville_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_liouville_eq

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_conformal_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_conformal_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_carleman_pythagoras_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_carleman_pythagoras_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_carleman_L2_est_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_carleman_L2_est_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_carleman_potential_L2_est_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_carleman_potential_L2_est_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.hilbert_carleman_weak_sol_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_carleman_weak_sol_exists

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.cta_carleman_weak_cgo_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_carleman_weak_cgo_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.jacobi_wronskian_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacobi_wronskian_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.riccati_ode_of_jacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riccati_ode_of_jacobi

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.gbAmp_norm_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gbAmp_norm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.gaussian_beam_cross_section_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_beam_cross_section_cancel

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.fermi_gaussian_beam_L2_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fermi_gaussian_beam_L2_residual

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.dksu_cgo_pair_to_attenuated_xray_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_cgo_pair_to_attenuated_xray_limit

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.isothermal_comm_VX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermal_comm_VX

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.isothermal_comm_VXperp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermal_comm_VXperp

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.isothermal_comm_XXperp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermal_comm_XXperp

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.pestov_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.geodesic_xray_injective_nonpos_curv_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_xray_injective_nonpos_curv_2D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.attenuated_xray_injective_small_param_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenuated_xray_injective_small_param_2D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.partialFourierX0_analytic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialFourierX0_analytic

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.partialFourierX0_eq_zero_of_small_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialFourierX0_eq_zero_of_small_interval

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.dksu_curved_anisotropic_calderon_3D_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_anisotropic_calderon_3D_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.dksu_curved_anisotropic_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_anisotropic_calderon_3D_capstone
