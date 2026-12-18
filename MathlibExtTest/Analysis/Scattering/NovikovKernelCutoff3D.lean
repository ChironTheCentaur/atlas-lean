/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelCutoff3D

open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.helmholtzGreen3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.locallyIntegrable_helmholtzGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_helmholtzGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.greenConv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenConv_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.integrable_mul_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_green

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.contDiff_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.fderiv_greenConv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_greenConv_apply

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.dirDeriv_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.contDiff_dirDeriv_of_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_dirDeriv_of_two

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.dirDeriv2_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv2_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.laplacian_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.greenConv_eq_integral_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenConv_eq_integral_add

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.laplacian_comp_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_add_left

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.helmholtz_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.dirDeriv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.dirDeriv2_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv2_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.laplacian_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mul

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.cutoffSource_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffSource_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.integrable_mul_of_integrableOn_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_integrableOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.dirDeriv_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_eq_zero_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.cutoffSource_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffSource_eq_zero_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.tsupport_cutoffSource_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_cutoffSource_subset

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.continuous_cutoffSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cutoffSource

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.helmholtz_cutoff_greenConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cutoff_greenConv

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.cutoff_representation_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_representation_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.cutoffSource_eq_zero_of_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffSource_eq_zero_of_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.cutoff_representation_shell_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_representation_shell_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.integrableOn_novikovKernel_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_novikovKernel_ball

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.novikovKernel_cutoff_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_cutoff_representation

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D.novikovKernel_cutoff_representation_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_cutoff_representation_shell

end MathlibExtTest.Analysis.Scattering.NovikovKernelCutoff3D
