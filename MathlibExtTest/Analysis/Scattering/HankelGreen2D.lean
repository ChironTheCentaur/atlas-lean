/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HankelGreen2D

/-!
# 2D Hankel / Green's function layer: API checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.HankelGreen2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HankelGreen2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_hankelInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_hankelInt

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelLead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelLead

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_sub_hankelLead_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_sub_hankelLead_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_hankel0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_hankel0

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.I_div_four_mul_hankelLead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.I_div_four_mul_hankelLead

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_farFieldCoeff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_farFieldCoeff2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_green2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.measurable_green2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_exp_mul_I_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_exp_mul_I_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.abs_inv_sqrt_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.abs_inv_sqrt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.quarter_hankel_err_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.quarter_hankel_err_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_green2D_sub_farFieldKernel2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_green2D_sub_farFieldKernel2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_farFieldKernel2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_farFieldKernel2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_volumePotential2D_sub_farField2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_volumePotential2D_sub_farField2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.integrable_green2D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.integrable_green2D_mul

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.tendsto_volumePotential2D_farField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.tendsto_volumePotential2D_farField2D

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_one_add_cpow_neg_half_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_one_add_cpow_neg_half_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelKernel_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankelInt_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_hankel0_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.norm_green2D_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.norm_green2D_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.integrableOn_green2D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.integrableOn_green2D_ball

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.integrable_green2D_mul_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.integrable_green2D_mul_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.HankelGreen2D.hankel0_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HankelGreen2D.hankel0_zero

end MathlibExtTest.Analysis.Scattering.HankelGreen2D
