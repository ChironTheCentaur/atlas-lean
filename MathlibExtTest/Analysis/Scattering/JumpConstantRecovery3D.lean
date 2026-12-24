/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.JumpConstantRecovery3D

open MathlibExt.Analysis.Scattering.JumpConstantRecovery3D

/--
info: 'MathlibExt.Analysis.Scattering.JumpConstantRecovery3D.contDiff_locPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_locPot

/--
info: 'MathlibExt.Analysis.Scattering.JumpConstantRecovery3D.divAnisoOpR_locPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpR_locPot

/--
info: 'MathlibExt.Analysis.Scattering.JumpConstantRecovery3D.gradVec_locPot_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_locPot_near

/--
info: 'MathlibExt.Analysis.Scattering.JumpConstantRecovery3D.jump_const_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jump_const_le

/--
info: 'MathlibExt.Analysis.Scattering.JumpConstantRecovery3D.rough_jump_constant_calderon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_jump_constant_calderon_3D
