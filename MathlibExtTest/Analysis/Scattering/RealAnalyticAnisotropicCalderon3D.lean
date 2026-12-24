/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

/-!
# Tests and axiom guards for `RealAnalyticAnisotropicCalderon3D` (AH33)

Verifies that every headline theorem in `RealAnalyticAnisotropicCalderon3D` depends strictly on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

#check @real_analytic_anisotropic_calderon_3D_capstone
#check @real_analytic_anisotropic_calderon_up_to_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.metricOfCond3D_bdryNormal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricOfCond3D_bdryNormal_iff

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.aniso_box_H1_apriori_est' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_box_H1_apriori_est

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.wkbQuasimode_H1_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wkbQuasimode_H1_uniform_bound

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.wkbQuasimode_L2_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wkbQuasimode_L2_residual

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.wkb_bilinear_asymptotic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wkb_bilinear_asymptotic_bound

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.aniso_bdry_value_determination_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_bdry_value_determination_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.aniso_bdry_normal_deriv_step_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_bdry_normal_deriv_step_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.aniso_full_boundary_jet_determination_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_full_boundary_jet_determination_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.real_analytic_anisotropic_calderon_bdryNormal_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_analytic_anisotropic_calderon_bdryNormal_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.hasEqualAnisoDtN_pushforward_of_fix_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasEqualAnisoDtN_pushforward_of_fix_bdry

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.real_analytic_anisotropic_calderon_up_to_diffeo_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_analytic_anisotropic_calderon_up_to_diffeo_3D

/--
info: 'MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.real_analytic_anisotropic_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_analytic_anisotropic_calderon_3D_capstone
