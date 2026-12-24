/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RungeAcrossJump3D

open MathlibExt.Analysis.Scattering.RungeAcrossJump3D

/--
info: 'MathlibExt.Analysis.Scattering.RungeAcrossJump3D.val_ae_zero_across_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms val_ae_zero_across_jump

/--
info: 'MathlibExt.Analysis.Scattering.RungeAcrossJump3D.runge_orthogonal_across' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_orthogonal_across

/--
info: 'MathlibExt.Analysis.Scattering.RungeAcrossJump3D.runge_density_across' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runge_density_across

/--
info: 'MathlibExt.Analysis.Scattering.RungeAcrossJump3D.rungeOuterApprox_across' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rungeOuterApprox_across
