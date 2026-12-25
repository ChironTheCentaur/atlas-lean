/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabJetBessel3D

open MathlibExt.Analysis.Scattering.W12StabJetBessel3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.projL_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms projL_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_sq_eq_sum_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_sum_proj

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_le_sum_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_sum_proj

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_of_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_of_proj

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.diagW_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagW_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_proj_diagL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_proj_diagL_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_diagL_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_diagL_comp

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.valW_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms valW_zero

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.valW_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms valW_succ

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.sum_norm_le_two_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_le_two_norm

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_cutExpVec_le_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutExpVec_le_diag

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_cutExpL_le_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutExpL_le_diag

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.conjE4_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjE4_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_conjE4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conjE4

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.conjLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conjLp_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_conjLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conjLp

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.starW_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms starW_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.inner_starW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_starW

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.orthonormal_starW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthonormal_starW

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_conjOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_conjOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_conjOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_conjOp

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.sum_singleL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_singleL_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.boxJoinFun_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxJoinFun_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.memLp_boxJoinFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_boxJoinFun

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_le_of_ae_eq_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ae_eq_restrict

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.boxJoinLin_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxJoinLin_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_proj_boxJoinLin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_proj_boxJoinLin_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_boxJoinLin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boxJoinLin_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.boxJoin_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxJoin_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.norm_proj_boxJoin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_proj_boxJoin_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.boxBump_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBump_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.abs_boxBump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_boxBump_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.jetC_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jetC_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.hρ_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hρ_box

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.boxJoin_boxPiece_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxJoin_boxPiece_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.cgoCutNorm_le_alphaJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoCutNorm_le_alphaJ

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.diagW_conjE4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagW_conjE4

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.conjE4_conjE4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjE4_conjE4

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.cgoCutNorm_conj_le_betaJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoCutNorm_conj_le_betaJ

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.sum_valW_sq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_valW_sq_mul

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_diag_planeJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_diag_planeJet

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_diag_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_diag_box

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_alphaJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_alphaJ

/--
info: 'MathlibExt.Analysis.Scattering.W12StabJetBessel3D.besselBound_betaJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_betaJ
