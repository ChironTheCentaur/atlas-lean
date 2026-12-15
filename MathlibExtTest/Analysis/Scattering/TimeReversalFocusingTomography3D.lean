/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D

/-!
# Time-Reversal Focusing Tomography in 3D: API and soundness checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.TimeReversalFocusingTomography3D

open MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.responseOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms responseOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.adjoint_responseOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_responseOp

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.timeReversalOp_isSelfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeReversalOp_isSelfAdjoint

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.inner_timeReversalOp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_timeReversalOp_self

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.re_inner_timeReversalOp_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_timeReversalOp_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_timeReversalOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_timeReversalOp

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_responseOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_responseOp_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.responseOp_apply_emit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms responseOp_apply_emit

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.adjoint_responseOp_apply_receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_responseOp_apply_receive

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.dortEigenvalue_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dortEigenvalue_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.dortEigenvalue_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dortEigenvalue_pos

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.timeReversalOp_apply_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeReversalOp_apply_eigen

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.timeReversalOp_apply_of_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeReversalOp_apply_of_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.timeReversalOp_pow_apply_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeReversalOp_pow_apply_eigen

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.responseOp_apply_emit_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms responseOp_apply_emit_sub

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_offDiag_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_offDiag_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.timeReversalOp_apply_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms timeReversalOp_apply_approx

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focus_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focus_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focus_self

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focus_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focus_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focus_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focus_other

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_noisyTimeReversal_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyTimeReversal_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.noisy_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.noisy_rayleigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_rayleigh_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.noisy_rayleigh_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_rayleigh_pos

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.noisy_image_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_image_stable

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.noisy_dort_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dort_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.greenFn_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenFn_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.greenFn_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenFn_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.im_greenFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_greenFn

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focalSpot_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focalSpot_zero

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.sinc_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinc_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.abs_focalSpot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_focalSpot_le

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focalSpot_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focalSpot_lt

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focalSpot_pi_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focalSpot_pi_div

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.focalSpot_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms focalSpot_pos

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.abs_focalSpot_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_focalSpot_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.integral_axial_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_axial_exp

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.im_greenFn_eq_axial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_greenFn_eq_axial

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.inner_conjVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_conjVec

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_conjVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conjVec

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.dortResponse_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dortResponse_entry

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.dortResponse_entry_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dortResponse_entry_symm

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.emittedField_conjVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms emittedField_conjVec

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.dort_concrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dort_concrete

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.conj_greenFn_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_greenFn_mul

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.greenFn_pair_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenFn_pair_coupling

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_dist_00' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_dist_00

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_dist_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_dist_10

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_dist_01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_dist_01

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_dist_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_dist_11

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.norm_greenFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenFn

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.witness_norm_greenVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_norm_greenVec

/--
info: 'MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D.twoScatterer_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoScatterer_witness

end MathlibExtTest.Analysis.Scattering.TimeReversalFocusingTomography3D
