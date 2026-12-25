/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabBoxRealise3D

open MathlibExt.Analysis.Scattering.W12StabBoxRealise3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_le_sqrt_of_besselBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_sqrt_of_besselBound

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.coeFn_oneCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_oneCoef

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.mulCoef_oneCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulCoef_oneCoef

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.mulCoef_oneCoef_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulCoef_oneCoef_comp

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.coefJ_oneCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coefJ_oneCoef

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_freq_mul_wInvSqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq_mul_wInvSqrt_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Lχ_opA_highCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Lχ_opA_highCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Ld_opA_highCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Ld_opA_highCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.comp_opAL_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_opAL_split

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Lφ_opAL_lowCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Lφ_opAL_lowCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Ld_opAL_lowCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Ld_opAL_lowCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Lφ_opAL_highCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Lφ_opAL_highCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Ld_opAL_highCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Ld_opAL_highCut_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Lφ_opAL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Lφ_opAL_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_Ld_opAL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_Ld_opAL_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_of_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_of_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.memLp_colConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_colConj

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.inner_colVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_colVec

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_colVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_colVec_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.continuous_inner_colVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_inner_colVec

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_le_sum_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_sum_euclid

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.continuous_colRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_colRow

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_colRow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_colRow_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.colBox_apply_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms colBox_apply_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_colBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_colBox

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_proj_colBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_proj_colBox

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.continuous_planeJetKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeJetKer

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.norm_planeJetKer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeJetKer_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.planeJet_apply_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeJet_apply_ae

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.sum_planeJetC_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_planeJetC_sq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_planeJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_planeJet

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_planeJet_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_planeJet_val

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.besselBound_planeJet_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms besselBound_planeJet_grad

/--
info: 'MathlibExt.Analysis.Scattering.W12StabBoxRealise3D.μBox3_real_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms μBox3_real_univ
