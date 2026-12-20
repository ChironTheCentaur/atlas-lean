/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND

/-!
# Axiom-Hygiene Tests for `TotalVariationPrimalDualTomographyND`

Verifies that every theorem of the total-variation Chambolle–Pock tomography module (Track V, rung V1) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.TotalVariationPrimalDualTomographyND

open MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.le_of_forall_le_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_of_forall_le_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.IsProxOn.variational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsProxOn.variational

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.two_inner_sub_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_inner_sub_sub

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.mul_mul_le_young'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_mul_le_young'

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.mul_mul_le_young' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_mul_le_young

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.inner_map_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_map_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_step

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cpEnergy_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cpEnergy_ge

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cpEnergy_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cpEnergy_zero

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_sum_gap_add_energy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_sum_gap_add_energy_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_sum_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_sum_gap_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.ergAvg_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ergAvg_mem

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.ConvexOn.le_ergAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ConvexOn.le_ergAvg

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_ergodic_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_ergodic_gap_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_iterates_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_iterates_bounded

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.cp_ergodic_gap_le_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cp_ergodic_gap_le_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.gradMat_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradMat_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.sum_shift_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_shift_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.sum_grad_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_grad_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.sum_mulVec_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mulVec_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvK_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvK_adj

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvK_inl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvK_inl

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvK_inr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvK_inr

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.norm_tvK_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tvK_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.frobSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvL_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvL_sq

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.norm_tvK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tvK_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_lag_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_lag_expand

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_lag_le_primal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_lag_le_primal

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.dualCert_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualCert_mem

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_lag_dualCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_lag_dualCert

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.clip_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clip_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.quad_prox_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quad_prox_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.posPart_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posPart_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvDualProx_isProx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvDualProx_isProx

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvPrimalProx_isProx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvPrimalProx_isProx

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvCX_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvCX_convex

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvCY_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvCY_convex

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvFs_convexOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvFs_convexOn

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvCPState_prev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvCPState_prev

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvCP_isCPIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvCP_isCPIter

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_step_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_step_admissible

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_cp_ergodic_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_cp_ergodic_gap_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_cp_primal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_cp_primal_le

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tv_cp_ergAvg_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tv_cp_ergAvg_mem

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.grad_stepImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_stepImage

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvValue_stepImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvValue_stepImage

/--
info: 'MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND.tvValue_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tvValue_const

end MathlibExtTest.Analysis.Scattering.TotalVariationPrimalDualTomographyND
