/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanBrownProduct3D

open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.norm_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.molG_smul_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms molG_smul_e0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.tendsto_lintegral_molT_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lintegral_molT_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.integrable_mul_of_memLp_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_memLp_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.memLp_two_of_lintegral'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_of_lintegral'

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.lintegral_sq_lt_top_of_memLp'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_sq_lt_top_of_memLp'

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.tendsto_integral_mul_of_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_mul_of_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.eventually_memLp_of_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_memLp_of_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.tendsto_lintegral_inner_molG_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lintegral_inner_molG_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.memLp_inner_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_inner_const

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.continuous_molG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_molG

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.MemLp.memL2Loc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemLp.memL2Loc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.MemL2Loc.integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2Loc.integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.continuous_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasCompactSupport_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasWeakGrad_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.ae_tendsto_molT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_tendsto_molT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.le_molT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_molT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasWeakGrad_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_inv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.integral_fderiv_apply_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_apply_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasWeakGrad_const_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_const_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.memLp_inv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_inv_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasWeakGrad_inv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_inv_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.norm_molG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_molG_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.abs_molT_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_molT_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.bumpSeq_rOut_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSeq_rOut_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.support_molT_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms support_molT_subset

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.hasWeakGrad_of_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_of_C1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.HasWeakGrad.apply_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HasWeakGrad.apply_C1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.habermanBrownIdentityL2_of_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBrownIdentityL2_of_R

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.support_molG_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms support_molG_subset

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.tsupport_subset_closedBall_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_subset_closedBall_add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.exists_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.tendsto_integral_mul_molT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_mul_molT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.gradient_molT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_molT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.HabWeakSolR.apply_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabWeakSolR.apply_weak

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.habBrownGapC_eq_zero_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGapC_eq_zero_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.habermanCGOModel_of_brownL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOModel_of_brownL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownProduct3D.habermanCGOSolutions_of_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutions_of_L2
