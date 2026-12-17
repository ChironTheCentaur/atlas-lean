/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND

/-!
# Axiom-Hygiene Tests for `GMRESAccretiveLippmannSchwingerSolverND`

Verifies that every theorem of the GMRES / Elman accretive Lippmann–Schwinger solver module
(Track AA, rung AA5) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND

open MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.krylovSpace_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krylovSpace_mono

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.self_mem_krylovSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_mem_krylovSpace

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.apply_mem_krylovSpace_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apply_mem_krylovSpace_succ

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.exists_isGMRESIterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isGMRESIterate

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.le_of_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_of_coercive

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_sub_smul_apply_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_smul_apply_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.exists_krylov_mrStep_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_krylov_mrStep_iterate

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_mrStep_iterate_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mrStep_iterate_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_gmres_le_mrStep_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gmres_le_mrStep_iterate

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.gmres_elman_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gmres_elman_sq

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.gmres_elman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gmres_elman

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.gmres_elman_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gmres_elman_rpow

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.re_inner_one_add_smul_RAR_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_one_add_smul_RAR_ge

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_one_add_smul_RAR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_one_add_smul_RAR_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.gmres_elman_one_add_smul_RAR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gmres_elman_one_add_smul_RAR

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.sub_one_add_comp_apply_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_one_add_comp_apply_sub

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.gmres_pushThrough_of_accretive_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gmres_pushThrough_of_accretive_factor

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.one_sub_comp_apply_pushThrough_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_comp_apply_pushThrough_eq

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.aestronglyMeasurable_indicator_LInfR3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_indicator_LInfR3

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.ae_norm_indicator_LInfR3_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_indicator_LInfR3_le'

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.aestronglyMeasurable_sqrtProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_sqrtProfile

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.ae_norm_sqrtProfile_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_sqrtProfile_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_sqrtMulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sqrtMulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.sqrtMulOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrtMulOp_symm

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.spatialProj_comp_sqrtMulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialProj_comp_sqrtMulOp

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.sqrtMulOp_comp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrtMulOp_comp_self

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.dampedHelmholtz3D_comp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz3D_comp_eq

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.sqrt_one_sub_inv_sq_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_one_sub_inv_sq_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.dampedHelmholtz3D_gmres_elman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz3D_gmres_elman

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.exists_dampedHelmholtz3D_gmres_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dampedHelmholtz3D_gmres_iterate

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.dampedHelmholtz3D_absorbing_gmres_elman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz3D_absorbing_gmres_elman

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.lInfToSupportedL2ND_coeFn_R3'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lInfToSupportedL2ND_coeFn_R3'

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.scatteredSource_comp_yukawaL2ToLInf_eq'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredSource_comp_yukawaL2ToLInf_eq'

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.norm_yukawaFourierOp3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_yukawaFourierOp3D_le

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.yukawa3D_gmres_elman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawa3D_gmres_elman

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.witnessSkewOp_accretive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witnessSkewOp_accretive

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.witnessProjOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witnessProjOp_symm

/--
info: 'MathlibExt.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND.not_coercive_one_add_sq_comp_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_coercive_one_add_sq_comp_witness

end MathlibExtTest.Analysis.Scattering.GMRESAccretiveLippmannSchwingerSolverND
