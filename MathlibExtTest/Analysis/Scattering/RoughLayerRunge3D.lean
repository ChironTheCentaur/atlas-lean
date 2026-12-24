/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RoughLayerRunge3D

open MathlibExt.Analysis.Scattering.RoughLayerRunge3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerRunge3D.hasWeakGrad_zeroExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasWeakGrad_zeroExt

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerRunge3D.integral_ibp_H10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_ibp_H10

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerRunge3D.val_ae_zero_of_rough_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms val_ae_zero_of_rough_orth

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerRunge3D.val_ae_zero_across_rough_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms val_ae_zero_across_rough_patch

/--
info: 'MathlibExt.Analysis.Scattering.RoughLayerRunge3D.patchRungeApprox_across_rough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms patchRungeApprox_across_rough
