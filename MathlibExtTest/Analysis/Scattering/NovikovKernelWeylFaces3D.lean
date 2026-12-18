/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovKernelWeylFaces3D

open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.helmholtzGreen3D_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_isometry

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.apply_two_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apply_two_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.abs_apply_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_apply_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.faceSpectral_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceSpectral_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.integral_mul_helmholtzGreen3D_eq_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_helmholtzGreen3D_eq_weyl

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.helmholtzBoundRadial_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.norm_weylOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_weylOut

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.integrable_weylOut_mul_faceSpectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_weylOut_mul_faceSpectral

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.continuous_horiz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_horiz

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.integrable_spectralIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_spectralIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.spectralFactor_combo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralFactor_combo

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.cutoffSource_eq_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffSource_eq_weyl

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.integrable_cutoffWeylIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cutoffWeylIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.swapIso_apply_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms swapIso_apply_two

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.faceIso_apply_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceIso_apply_two

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.continuous_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coord

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.continuous_faceCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_faceCoord

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.isOpen_openCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_openCube

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.closedBall_subset_openCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_openCube

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.mem_openCube_of_forall_faceCoord_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_openCube_of_forall_faceCoord_lt

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.measurableSet_facePiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_facePiece

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.pairwise_disjoint_facePiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairwise_disjoint_facePiece

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.mem_iUnion_facePiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_iUnion_facePiece

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.mem_openCube_of_notMem_iUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_openCube_of_notMem_iUnion

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.faceIso_apply_two_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceIso_apply_two_ge

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.cutoffSource_eq_zero_of_eq_one_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffSource_eq_zero_of_eq_one_on

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.cutoff_representation_faces_of_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_representation_faces_of_free

/--
info: 'MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D.novikovKernel_cutoff_representation_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovKernel_cutoff_representation_faces

end MathlibExtTest.Analysis.Scattering.NovikovKernelWeylFaces3D
