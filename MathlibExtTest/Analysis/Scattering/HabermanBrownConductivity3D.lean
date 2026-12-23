/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.pos_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCond.pos_at

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.dg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCond.dg_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCond.abs_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.aesm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCond.aesm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2Loc.bdd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2Loc.bdd_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2LocV.bdd_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2LocV.bdd_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2LocV.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2LocV.add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2LocV.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2LocV.sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2Loc.locallyIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2Loc.locallyIntegrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2LocV.locallyIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2LocV.locallyIntegrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.locallyIntegrable_bdd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_bdd_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.cond_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cond_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.memLp_two_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habWeakSolR_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWeakSolR_conductivity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.MemL2LocV.inner_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MemL2LocV.inner_const

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habCond_inv_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCond_inv_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.hasWeakGrad_ratio_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_ratio_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.ratio_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ratio_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habCond_ratio_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCond_ratio_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habBrownGap_eq_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGap_eq_conductivity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habWronskian_eq_neg_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWronskian_eq_neg_conductivity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.abs_exp_sub_one_le_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_exp_sub_one_le_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.hasWeakGrad_const_mul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_const_mul'

/--
info: 'MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.habCond_of_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCond_of_exp
