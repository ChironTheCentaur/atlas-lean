/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D

/-!
# AKNS / Zakharov–Shabat Riemann–Hilbert inverse scattering: API & Axiom Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D

open MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.trace_aknsMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_aknsMatrix

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.aknsMatrix_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aknsMatrix_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_const

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.isAKNSSolution_focusing_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAKNSSolution_focusing_conj

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_add_normSq_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_add_normSq_const

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_decomp

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.scatteringCoeffs_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringCoeffs_eq

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_decomp

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_a_add_normSq_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_a_add_normSq_b

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.one_add_normSq_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_normSq_reflection

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.conj_exp_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_exp_phase

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_phase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_phase_mul

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.det_jumpMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_jumpMatrix

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jumpMatrix_isHermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpMatrix_isHermitian

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jumpMatrix_quadForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpMatrix_quadForm

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jumpMatrix_quadForm_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpMatrix_quadForm_pos

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.smallNorm_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smallNorm_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.smallNorm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smallNorm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.smallNorm_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smallNorm_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.smallNorm_neumann_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smallNorm_neumann_solves

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.smallNorm_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smallNorm_existsUnique

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tanh_sq_add_inv_cosh_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanh_sq_add_inv_cosh_sq

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tanhC_sq_add_sechC_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanhC_sq_add_sechC_sq

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_tanh_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_tanh_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_inv_cosh_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_inv_cosh_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_tanhC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_tanhC

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_sechC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sechC

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.hasDerivAt_cexp_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_neg_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.solitonR_eq_neg_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonR_eq_neg_conj

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jostM_isAKNSSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jostM_isAKNSSolution

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jostN_isAKNSSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jostN_isAKNSSolution

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_jostM_jostN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_jostM_jostN

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.add_I_mul_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms add_I_mul_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.sub_I_mul_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_I_mul_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_jost_eq_scatA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_jost_eq_scatA

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.conj_exp_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_exp_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.wronskian_conj_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_conj_swap

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jost_decomp_reflectionless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_decomp_reflectionless

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_jostN_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_jostN_normalized

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_scatA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_scatA

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jost_b_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_b_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_cosh_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cosh_atTop

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_cosh_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cosh_atBot

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tanh_eq_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanh_eq_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tanh_eq_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanh_eq_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_tanh_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanh_atTop

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_tanh_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanh_atBot

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_lin_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lin_atTop

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_lin_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lin_atBot

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_tanhC_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanhC_atTop

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_tanhC_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanhC_atBot

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_sechC_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sechC_atTop

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_sechC_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sechC_atBot

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_mul_div_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_mul_div_cancel

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_neg_mul_div_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_mul_div_cancel

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jost_asymptotics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_asymptotics

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.scatA_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatA_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_mul_one_sub_tanh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_mul_one_sub_tanh

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_neg_mul_one_add_tanh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_mul_one_add_tanh

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_boundState_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_boundState_left

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.exp_boundState_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_boundState_right

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jostM_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jostM_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jostN_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jostN_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jostM_eq_neg_jostN_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jostM_eq_neg_jostN_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_jostM_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_jostM_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.inv_cosh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_cosh_le

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.continuous_inv_cosh_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_inv_cosh_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.integrable_inv_cosh_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_inv_cosh_lin

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.integrable_normSq_jostM_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_normSq_jostM_boundState

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.normSq_solitonQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_solitonQ

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.integral_normSq_solitonQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_normSq_solitonQ

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_ratio

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.tendsto_mul_scatA_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mul_scatA_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.trace_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_identity

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reconstruction

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.solitonQ_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonQ_eq

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.jumpMatrix_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpMatrix_zero

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.reflection_soliton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflection_soliton

/--
info: 'MathlibExt.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D.riemannHilbertAKNSInverseScattering1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemannHilbertAKNSInverseScattering1D

end MathlibExtTest.Analysis.Scattering.RiemannHilbertAKNSInverseScattering1D
