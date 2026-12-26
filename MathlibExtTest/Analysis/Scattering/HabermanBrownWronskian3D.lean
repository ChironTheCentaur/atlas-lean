/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habermanBrownIdentityX_of_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBrownIdentityX_of_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habBrownGapC_eq_zero_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGapC_eq_zero_X

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habermanCGOSolutionsL2_of_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutionsL2_of_X

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habermanCGOModel_of_brownX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOModel_of_brownX

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.inner_gradient_eq_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_gradient_eq_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.hasWeakGrad_smooth_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_smooth_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.hasWeakGrad_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_comp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.truncS_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncS_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.contDiff_truncS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_truncS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.hasDerivAt_truncS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_truncS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.deriv_truncS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_truncS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.abs_deriv_truncS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_truncS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.abs_truncS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_truncS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.abs_truncS_le_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_truncS_le_const

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.tendsto_deriv_truncS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_deriv_truncS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.tendsto_truncS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_truncS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.continuous_gradient_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gradient_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.gradient_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_of_notMem_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.hasCompactSupport_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_gradient

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.gradient_eq_zero_of_eqOn_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_eq_zero_of_eqOn_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.memLp_inner_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_inner_gradient

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.brown_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms brown_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.brown_pointwise_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms brown_pointwise_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.HabWeakSolR.apply_mul_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabWeakSolR.apply_mul_global

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.exists_smooth_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.HabWeakSolR.apply_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabWeakSolR.apply_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.locallyIntegrable_inner_of_memL2LocV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_inner_of_memL2LocV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.HabBrownPairX.locInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabBrownPairX.locInt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.brown_wronskian_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms brown_wronskian_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habBrown_cutoff_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrown_cutoff_identity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habBrownGap_eq_neg_wronskian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGap_eq_neg_wronskian

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habWronskian_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWronskian_indep

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habermanBrownIdentityX_of_wronskian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBrownIdentityX_of_wronskian

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habWronskian_eq_zero_of_brown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWronskian_eq_zero_of_brown

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D.habermanCGOModel_of_wronskian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOModel_of_wronskian
