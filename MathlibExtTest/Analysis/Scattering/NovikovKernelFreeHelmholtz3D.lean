/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.hasFDerivAt_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_dirDeriv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.fderiv_dirDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_dirDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.hasCompactSupport_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_dirDeriv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.hasCompactSupport_dirDeriv2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_dirDeriv2

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integral_mul_dirDeriv2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_dirDeriv2_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.laplacian_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.continuous_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.laplacian_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_zero_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.hasCompactSupport_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integral_mul_laplacian_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_laplacian_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integral_mul_helmholtz_of_eig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_helmholtz_of_eig

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.contDiff_two_of_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_two_of_top

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physPot_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_distributional

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integral_eq_setIntegral_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_setIntegral_box

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.faddeevPot_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevPot_distributional

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integrable_faddeevPot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_faddeevPot_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integrable_physPot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_physPot_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.novikovQ_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovQ_distributional

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.ball_subset_boxSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_subset_boxSet

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.closedBall_subset_ball_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_ball_half

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.novikovQ_weak_helmholtz_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovQ_weak_helmholtz_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physPot_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physPot_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physPot_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physTotal_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_add

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physTotal_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_smul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physTotal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.physTotal_herglotzL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physTotal_herglotzL2

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.norm_exp_neg_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_neg_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.integrable_farFieldPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_farFieldPairing

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.herglotz_pairing_eq_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_pairing_eq_farField

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D.herglotz_double_pairing_eq_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_double_pairing_eq_farField

end MathlibExtTest.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
