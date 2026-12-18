/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D

/-!
# 2D nonlinear physical Mandache optimality: API checks

Every declaration of `MandacheNonlinearOptimality2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.pow_div_factorial_le_exp_mul_exp_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.pow_div_factorial_le_exp_mul_exp_neg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_exp_sub_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_exp_sub_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sideIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sideIdx

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.card_sideIdx_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.card_sideIdx_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.le_of_mem_sideIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.le_of_mem_sideIdx

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dirMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dirMono

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.spaceMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.spaceMono

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sideScal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sideScal

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.abs_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.abs_coord_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.abs_dirMono_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.abs_dirMono_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_spaceMono_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_spaceMono_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.continuous_spaceMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.continuous_spaceMono

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_sideScal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_sideScal_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inner_eq_coords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inner_eq_coords

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorPoly

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylor_term_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylor_term_eq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorPoly_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.taylorPoly_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_sum_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_sum_smul

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.ae_norm_le_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.ae_norm_le_ball

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_spaceMono_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_spaceMono_le'

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_spaceMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_spaceMono

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.monoLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.monoLp

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_monoLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_monoLp_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_obsMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_obsMono

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsMonoLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsMonoLp

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsMonoLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsMonoLp_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.incTay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.incTay

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsTay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.obsTay

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_incTay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_incTay

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_obsTay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coeFn_obsTay

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.planeWave2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.planeWave2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_I_mul_inner_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_I_mul_inner_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_planeWave_sub_taylorPoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_planeWave_sub_taylorPoly_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_inc_sub_incTay_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_inc_sub_incTay_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.conj_obsWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.conj_obsWeight

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsVec_sub_obsTay_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsVec_sub_obsTay_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsVec_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_obsVec_le'

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataFF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataFF

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.topOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.topOp

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataFF_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataFF_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeIdx

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.card_modeIdx_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.card_modeIdx_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeCoef

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeBasis

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_modeBasis_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_modeBasis_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inner_obsTay_incTay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inner_obsTay_incTay

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tailConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tailConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_modeSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_modeSum_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coefConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coefConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.scal_mul_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.scal_mul_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_modeCoef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_modeCoef_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_le_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_le_modes

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.Torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.Torus

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.DataSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.DataSpace

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memℓp_dataFF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memℓp_dataFF

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataVec

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataVec_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dataVec_apply

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_dataFF_sub_le_dist

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_dataVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_dataVec_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.InClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.InClass

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classTail

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classCoef

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classTail_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classTail_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classCoef_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.classCoef_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_contrastLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_contrastLp_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_topOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_topOp_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tailConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tailConst_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coefConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coefConst_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.ContrastSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.ContrastSpace

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_of_inClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.memLp_of_inClass

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.toE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.toE

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.Kset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.Kset

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd_spec

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeE

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeE_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.modeE_spec

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₀

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₀_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₀_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverConst

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exists_partition_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exists_partition_fwd

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.lt_of_tent_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.lt_of_tent_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.continuous_tent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.continuous_tent

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_sub

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridS

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.cellCentre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.cellCentre

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.two_mul_le_abs_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.two_mul_le_abs_grid

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridS_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridS_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_mul_tent_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.tent_mul_tent_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_lt_of_tent_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_lt_of_tent_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridTerm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridTerm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_eq_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_eq_single

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.gridProfile_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packContrast

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inClass_packContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.inClass_packContrast

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_toLp_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.norm_toLp_sq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_toE_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_toE_sq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_toE_eq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.dist_toE_eq_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.hasCompactSupport_tent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.hasCompactSupport_tent

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integrable_tent_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integrable_tent_sq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_tent_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_tent_sq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_tent_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_tent_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.cellEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.cellEquiv

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sq_gridProfile_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sq_gridProfile_sub

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_packContrast_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.integral_packContrast_sub

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packσ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packσ

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sum_ne_eq_hammingDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sum_ne_eq_hammingDist

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packA

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sq_packA_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.sq_packA_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packAmp_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packA_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packA_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exists_packing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exists_packing

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSet

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.packSep_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exp_le_two_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.exp_le_two_pow

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₃' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₃

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheC₄' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheC₄

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheConst2D

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheNoise2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheNoise2D

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₃_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.coverC₃_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheC₄_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheC₄_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheConst2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheConst2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheNoise2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandacheNoise2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.hcov_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.hcov_fwd

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.log_C₄_div_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.log_C₄_div_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd_log_minimax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.fwd_log_minimax

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_log_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_log_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_log_lower_bound_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_log_lower_bound_sq

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_no_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_no_holder

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder

/--
info: 'MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.logType_sharp2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D.logType_sharp2D
