/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrameDist_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrameDist_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrameDist_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrameDist_comm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.norm_habSym_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habSym_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.norm_le_five_mul_habWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_five_mul_habWeight

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habermanLemma63_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanLemma63_weight

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habWeight_eq_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWeight_eq_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.rpow_le_of_two_sided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_le_of_two_sided

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habermanLemma63' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanLemma63

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.tildeS_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tildeS_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.tildeS_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tildeS_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.sub_tildeS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_tildeS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.tildeS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tildeS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.norm_sq_e2_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_e2_e3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.inner_e1_e2_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_e1_e2_e3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habZeta_tilde_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habZeta_tilde_add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.norm_tilde_e2_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tilde_e2_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrameDist_tildeFrame₁_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrameDist_tildeFrame₁_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrameDist_tildeFrame₂_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrameDist_tildeFrame₂_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habXHat_tilde₁_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_tilde₁_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habXHat_tilde₂_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_tilde₂_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrame_neg_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrame_neg_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habFrameDist_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habFrameDist_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habPotSmall_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotSmall_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habMulSmall_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMulSmall_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habX_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habX_half_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habSmallAt_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSmallAt_transfer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habSmallAt_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSmallAt_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habSmallAt_tilde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSmallAt_tilde

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habermanBrownIdentityR_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBrownIdentityR_self

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habBrownGapC_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGapC_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.exists_unit_perp_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_perp_frame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.exists_habTriple_of_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habTriple_of_perp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.habermanCGOModel_of_brown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOModel_of_brown

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownCGO3D.haberman_w13_calderon_3D_of_brown_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_w13_calderon_3D_of_brown_conditional
