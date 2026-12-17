/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D

/-!
# Rough-surface Bragg scattering tomography: API checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D`
and confirms each depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D

open MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.vertWave_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertWave_sq

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.im_vertWave_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_vertWave_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.vertWave_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertWave_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.vertWave_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertWave_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.vertWave_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertWave_of_gt

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.norm_charW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_charW

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.charW_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charW_add_left

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.charW_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charW_add_right

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.charW_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charW_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.norm_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mode

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.tendsto_mode_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mode_of_gt

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.norm_mode_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mode_of_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.charW_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charW_injective

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.linearIndependent_charHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearIndependent_charHom

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.coeff_eq_of_sum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeff_eq_of_sum_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.profile_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profile_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.hasDerivAt_cexp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_mul

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.deriv_flatD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_flatD

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.deriv_deriv_flatN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_deriv_flatN

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.firstOrder_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstOrder_zero

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.deriv_firstOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_firstOrder

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.deriv_profile_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_profile_dir

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.shifted_coeff_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_coeff_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.dirichlet_bc_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_bc_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.neumann_bc_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumann_bc_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.neumann_bc_braggN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumann_bc_braggN

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.neumann_wood_nogo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumann_wood_nogo

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.vertWave_ne_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertWave_ne_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.norm_vertWave_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_vertWave_of_le

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.recoverD_braggD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recoverD_braggD

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.norm_recoverD_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_recoverD_sub

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.sum_norm_sq_recoverD_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_recoverD_sub

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.observableSet_eq_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms observableSet_eq_ball

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.symmetric_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmetric_incidence

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.eq_of_braggD_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_braggD_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.tendsto_firstOrder_sub_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_firstOrder_sub_of_eqOn

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.exists_invisible_surface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invisible_surface

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.recoverN_braggN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recoverN_braggN

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.braggN_eq_zero_of_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms braggN_eq_zero_of_blind

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.symmetric_incidence_neumann' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmetric_incidence_neumann

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.eq_of_braggN_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_braggN_eq

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.profile_add_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profile_add_period

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.firstOrder_add_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstOrder_add_period

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.finite_propagating_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_propagating_orders

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.mem_woodSet_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_woodSet_iff

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.phaseCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.hasFDerivAt_const_mul_charW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_const_mul_charW

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.fderiv_fderiv_const_mul_charW_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_const_mul_charW_apply

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.laplacian_const_mul_charW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_const_mul_charW

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.contDiff_const_mul_charW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_const_mul_charW

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.laplacian_sum_charW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sum_charW

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.helmholtz_firstOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_firstOrder

/--
info: 'MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D.roughSurfaceBraggScatteringTomography3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roughSurfaceBraggScatteringTomography3D

end MathlibExtTest.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D
