/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D`

Axiom hygiene checks: every theorem of the half-space image-kernel, subsurface Born and
depth-attenuation module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HalfSpaceBoundaryTomography3D

open MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.inner_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_e3

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.e3_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms e3_inner

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e3

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_apply_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_apply_two

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_apply_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_apply_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_add

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_sub

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_smul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_e3

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirror_eq_self_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirror_eq_self_iff

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.inner_mirror_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mirror_left

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.inner_mirror_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mirror_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_sub_mirror_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_mirror_sq

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_sub_le_norm_sub_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_norm_sub_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_mirror_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mirror_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_sub_mirror_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_mirror_comm

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.mirrorLIE_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mirrorLIE_apply

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.integral_comp_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.abs_apply_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_apply_two_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.Interface.sign_mul_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Interface.sign_mul_sign

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.Interface.norm_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Interface.norm_sign

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.helmholtzGreen3D_congr_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_congr_norm

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceGreen_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceGreen_symm

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceGreen_mirror_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceGreen_mirror_left

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceGreen_dirichlet_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceGreen_dirichlet_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceGreen_neumann_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceGreen_neumann_trace

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_halfSpaceGreen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_halfSpaceGreen_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_helmholtzGreen3D_sub_mirror_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_sub_mirror_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_halfSpaceGreen_le_of_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_halfSpaceGreen_le_of_upper

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.hasFDerivAt_halfSpaceGreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_halfSpaceGreen

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.helmholtz_halfSpaceGreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_halfSpaceGreen

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.helmholtz_halfSpaceGreen_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_halfSpaceGreen_upper

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.hasDerivAt_halfSpaceGreen_neumann_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_halfSpaceGreen_neumann_normal

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.planeWaveFun_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceIncident_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceIncident_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceIncident_dirichlet_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceIncident_dirichlet_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceIncident_mirror_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceIncident_mirror_dir

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.contDiff_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.helmholtz_halfSpaceIncident' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_halfSpaceIncident

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_halfSpaceGreen_sub_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_halfSpaceGreen_sub_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_fourierPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierPhase

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.continuous_fourierPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierPhase

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.fourierPhase_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierPhase_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.evenExt_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evenExt_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.evenExt_eq_of_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evenExt_eq_of_upper

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.fourierExt_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierExt_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.integrable_fourierPhase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_fourierPhase_mul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.integrable_comp_mirror' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_comp_mirror

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceBornFarField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceBornFarField_eq

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceBornFarField_neumann_grazing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceBornFarField_neumann_grazing

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceBornFarField_dirichlet_grazing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceBornFarField_dirichlet_grazing

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceBornFarField_specular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceBornFarField_specular

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.surfaceBornData_dirichlet_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surfaceBornData_dirichlet_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.surfaceBornData_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surfaceBornData_smul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.le_norm_sub_of_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_sub_of_depth

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.norm_surfaceBornData_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_surfaceBornData_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.strength_recovery_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strength_recovery_error_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.strength_two_point_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strength_two_point_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.subsurface_depth_attenuation_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsurface_depth_attenuation_stability

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.halfSpaceGreen_neumann_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSpaceGreen_neumann_origin

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.re_helmholtzGreen3D_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_helmholtzGreen3D_sq

/--
info: 'MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D.subsurface_profile_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsurface_profile_nonvacuous

end MathlibExtTest.Analysis.Scattering.HalfSpaceBoundaryTomography3D
