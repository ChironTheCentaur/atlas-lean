/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightNecessity3D

/-!
# Axiom Hygiene Tests for `LimitingCarlemanWeightNecessity3D` (AH83 necessity rungs)
-/

open MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ricci_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ricci_identity

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.riem4_contract_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riem4_contract_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.chr2_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chr2_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ricci_identity_chr2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ricci_identity_chr2

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_eq_sum_riem4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_eq_sum_riem4

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.riem4_chr2_contract_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riem4_chr2_contract_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilM_dCommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilM_dCommute

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prodM_dCommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodM_dCommute

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilM_gSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilM_gSymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prodM_gSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodM_gSymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.real_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_core

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ginv_mul_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ginv_mul_g

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ginv_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ginv_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.dMat_ginv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dMat_ginv

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.d_ginv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d_ginv

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.pbracket_hess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pbracket_hess

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.hess2_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hess2_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.hess2_vecN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hess2_vecN

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.symA_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symA_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.symB_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symB_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.pbracket_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pbracket_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.isLCW_conformal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLCW_conformal_iff

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.hess2_eq_zero_of_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hess2_eq_zero_of_isLCW

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.chr2_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chr2_lower

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.covT2_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms covT2_g

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ricci_identity_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ricci_identity_two

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.bianchi_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bianchi_first

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.rlow_antisymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rlow_antisymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.riem4_antisymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riem4_antisymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.rlow_antisymm'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rlow_antisymm'

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.rlow_bianchi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rlow_bianchi

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.sum_g_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_g_raise

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.rlow_contract_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rlow_contract_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_eq_rlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_eq_rlow

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decomp

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.col_cond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms col_cond

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.row_cond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms row_cond

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cross_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_kernel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.q_rank_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms q_rank_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.adj_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adj_cross

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric_shape

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.covT2_sigma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms covT2_sigma

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cotton32_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cotton32_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cy64_mul_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cy64_mul_raise

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.det_cyAt_eq_zero_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cyAt_eq_zero_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.r3_pointsSeparate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms r3_pointsSeparate

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_parallel_dx0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_parallel_dx0

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_det_cyAt_eq_zero_via_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_det_cyAt_eq_zero_via_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.det_cyAt_eq_zero_of_isLCW_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cyAt_eq_zero_of_isLCW_unit

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.det_cyAt_eq_zero_of_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cyAt_eq_zero_of_isLCW

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilOn_det_cyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilOn_det_cyAt

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilOn_gSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilOn_gSymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilOn_posDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilOn_posDef

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.gradSq_ne_zero_of_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradSq_ne_zero_of_isLCW

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.detCYNecessary_of_cottonDetConformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detCYNecessary_of_cottonDetConformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilOn_not_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilOn_not_isLCW
