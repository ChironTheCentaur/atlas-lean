/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-!
# Bukhgeim CGO Cauchy Transforms on a Disc: API Checks

Verifies the main theorems of `MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCauchyTransform2D

open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.sq_lintegral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.sq_lintegral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.lintegral_sq_le_of_isSchurKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.lintegral_sq_le_of_isSchurKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.ae_integrable_section_of_isSchurKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.ae_integrable_section_of_isSchurKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.memLp_kernelApply_of_isSchurKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.memLp_kernelApply_of_isSchurKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_schurOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_schurOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.schurOp_add_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.schurOp_add_kernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.schurOp_eq_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.schurOp_eq_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_schurOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_schurOp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.lintegral_ball_inv_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.lintegral_ball_inv_dist

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isSchurKernel_of_le_coulombCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isSchurKernel_of_le_coulombCut

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.IsCauchyType.isSchurKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.IsCauchyType.isSchurKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.IsCauchyType.isCompactOperator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.IsCauchyType.isCompactOperator

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeimPhase_eq_chirp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeimPhase_eq_chirp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeimPhase_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeimPhase_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_cauchyKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_cauchyKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_conjCauchyKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_conjCauchyKernel

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_dbarInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_dbarInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_dInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_dInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_twistedDbarInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_twistedDbarInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_dInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_dInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_dbarInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.isCompactOperator_dbarInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_integral_mul_bukhgeimPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_integral_mul_bukhgeimPhase

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_integral_mul_bukhgeimPhase_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_integral_mul_bukhgeimPhase_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_twistedDbarInv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.tendsto_twistedDbarInv_apply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.norm_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeim_cgo_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D.bukhgeim_cgo_remainder

end MathlibExtTest.Analysis.Scattering.BukhgeimCauchyTransform2D
