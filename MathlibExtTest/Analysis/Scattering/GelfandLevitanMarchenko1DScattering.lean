/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering

/-!
# Gelfand–Levitan–Marchenko 1D scattering: API & axiom checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.GelfandLevitanMarchenko1DScattering

open MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonDen_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonDen_pos

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.marchenkoResidual_soliton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms marchenkoResidual_soliton

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.expE_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expE_pos

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.expE_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expE_center

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonPotential_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonPotential_eq

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_expE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_expE

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonKernel_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonKernel_diag

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_solitonKernel_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_solitonKernel_diag

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonPotential_eq_neg_two_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonPotential_eq_neg_two_deriv

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tanhE_eq_tanh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanhE_eq_tanh

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_tanhE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_tanhE

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_dtanhE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_dtanhE

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonPotential_eq_dtanhE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonPotential_eq_dtanhE

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_cexp_ikx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_ikx

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_jost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_jost

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.hasDerivAt_jostD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_jostD

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.solitonDen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solitonDen_eq

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_eq_transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_eq_transform

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tendsto_expE_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_expE_atTop

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tendsto_inv_expE_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_inv_expE_atBot

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tendsto_tanhE_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanhE_atTop

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tendsto_tanhE_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tanhE_atBot

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.norm_transmission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transmission

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_sub

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.tendsto_cexp_mul_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cexp_mul_zero

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_asymp_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_asymp_atTop

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_asymp_atBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_asymp_atBot

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_boundState

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.boundState_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundState_pos

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.boundState_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundState_le

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.continuous_boundState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_boundState

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.integrable_boundState_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_boundState_sq

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.integral_boundState_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boundState_sq

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.integral_boundState_sq_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boundState_sq_center

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.integral_Ioi_sum_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_sum_exp

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.marchenkoResidual_degenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms marchenkoResidual_degenerate

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.kayMoses_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kayMoses_row

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.kayMoses_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kayMoses_det_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.kayMosesSol_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kayMosesSol_spec

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.kayMosesSol_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kayMosesSol_unique

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.marchenkoResidual_kayMoses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms marchenkoResidual_kayMoses

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.marchenkoF_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms marchenkoF_one

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.degenerateKernel_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degenerateKernel_one

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.kayMosesPotential_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kayMosesPotential_one

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.jost_schrodinger_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jost_schrodinger_deriv

/--
info: 'MathlibExt.Analysis.Scattering.GelfandLevitanMarchenko1DScattering.gelfandLevitanMarchenko1DScattering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gelfandLevitanMarchenko1DScattering

end MathlibExtTest.Analysis.Scattering.GelfandLevitanMarchenko1DScattering
