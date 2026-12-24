/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RoughLayerJump3D

open MathlibExt.Analysis.Scattering.RoughLayerJump3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerJump3D.exists_rough_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_rough_potential

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerJump3D.interiorTransfer3D_patch_of_runge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interiorTransfer3D_patch_of_runge

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerJump3D.jump_const_le_rough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jump_const_le_rough
