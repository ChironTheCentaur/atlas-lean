/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D

/-!
# Factorization method for 3D inverse obstacle scattering: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseObstacleFactorizationMethod3D

open MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.mem_range_iff_inner_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_range_iff_inner_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.mem_range_iff_inner_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_range_iff_inner_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.range_subset_of_adjoint_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_subset_of_adjoint_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.inner_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.norm_inner_self_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_self_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.factorization_form_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_form_bounds

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.mem_range_iff_inf_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_range_iff_inf_criterion

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.norm_sq_apply_eq_of_isSelfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_apply_eq_of_isSelfAdjoint

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.range_eq_of_sqrt_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_eq_of_sqrt_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.range_sqrt_eq_of_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_sqrt_eq_of_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.range_fourthRoot_eq_of_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_fourthRoot_eq_of_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.inner_fSharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fSharp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.fSharp_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fSharp_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.fSharp_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fSharp_coercive

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.fSharp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fSharp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.range_sqrt_fSharp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_sqrt_fSharp_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.inner_basis_apply_of_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_basis_apply_of_eigen

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.picard_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms picard_criterion

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.apply_eq_sqrt_smul_of_mul_self_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apply_eq_sqrt_smul_of_mul_self_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.picard_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms picard_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.factorization_method_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_method_criterion

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.matOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.adjoint_matOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_matOp

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.matOp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matOp_mul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.star_pointFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_pointFarField

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.bornPointFarFieldMatrix_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPointFarFieldMatrix_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.bornPointFarFieldOp_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPointFarFieldOp_factorization

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.inner_matOp_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_matOp_diagonal

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.diagonal_form_props' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_form_props

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.exists_unit_inner_eq_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_inner_eq_norm

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.inner_lt_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_lt_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.norm_cos_smul_add_sin_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_smul_add_sin_smul

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.norm_exp_circle_mul_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_circle_mul_I

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.pointFarField_coeff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointFarField_coeff_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.pointScatterer_range_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointScatterer_range_test

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.pointSourceVec_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSourceVec_mem_range

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.pointScatterer_factorization_method' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointScatterer_factorization_method

/--
info: 'MathlibExt.Analysis.Scattering.InverseObstacleFactorizationMethod3D.pointScatterer_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointScatterer_witness

end MathlibExtTest.Analysis.Scattering.InverseObstacleFactorizationMethod3D
