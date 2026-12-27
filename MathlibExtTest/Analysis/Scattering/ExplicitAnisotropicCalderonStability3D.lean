/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D

/-!
# Verification Test Twin for `ExplicitAnisotropicCalderonStability3D` (AH37)

Verifies type-checking and standard-axiom purity (`propext`, `Classical.choice`, `Quot.sound`)
of all core theorems in `MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D

#check explicit_anisotropic_calderon_stability_3D_capstone
#check @rough_holder_aniso_bdry_lipschitz_stability_3D
#check @rough_holder_aniso_bdry_holder_stability_3D
#check @real_analytic_aniso_interior_L2_holder_stability_3D
#check @pestov_attenuated_xray_stability_2D
#check @dksu_curved_anisotropic_double_log_stability_3D
#check @rough_cta_double_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.abs_entry_le_of_mat_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_entry_le_of_mat_elliptic

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.abs_entry_le_of_isAnisoElliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_entry_le_of_isAnisoElliptic

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.aniso_bdry_normal_gauge_inversion_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_bdry_normal_gauge_inversion_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.rough_holder_aniso_bdry_lipschitz_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_holder_aniso_bdry_lipschitz_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.rough_holder_aniso_bdry_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_holder_aniso_bdry_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.real_analytic_aniso_line_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_analytic_aniso_line_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.real_analytic_aniso_interior_L2_holder_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_analytic_aniso_interior_L2_holder_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.pestov_attenuated_xray_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_attenuated_xray_stability_2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.partialFourierX0C_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialFourierX0C_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.partialFourierX0C_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialFourierX0C_differentiable

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.norm_partialFourierX0C_strip_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_partialFourierX0C_strip_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.intervalIntegral_norm_sq_le_fourier_split_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegral_norm_sq_le_fourier_split_1D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.dksu_double_log_potential_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_double_log_potential_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.cta_potential_to_conformal_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_potential_to_conformal_L2_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.dksu_curved_anisotropic_double_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_anisotropic_double_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.rough_cta_double_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_cta_double_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D.explicit_anisotropic_calderon_stability_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_anisotropic_calderon_stability_3D_capstone
