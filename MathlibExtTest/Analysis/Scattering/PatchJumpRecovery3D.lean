/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PatchJumpRecovery3D

open MathlibExt.Analysis.Scattering.PatchJumpRecovery3D

/--
info: 'MathlibExt.Analysis.Scattering.PatchJumpRecovery3D.jump_inclusion_eq_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jump_inclusion_eq_patch

/--
info: 'MathlibExt.Analysis.Scattering.PatchJumpRecovery3D.alessandrini_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alessandrini_patch

/--
info: 'MathlibExt.Analysis.Scattering.PatchJumpRecovery3D.backgroundTransfer3D_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms backgroundTransfer3D_patch

/--
info: 'MathlibExt.Analysis.Scattering.PatchJumpRecovery3D.interiorTransfer3D_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interiorTransfer3D_patch

/--
info: 'MathlibExt.Analysis.Scattering.PatchJumpRecovery3D.jump_const_le_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jump_const_le_patch
