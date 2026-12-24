/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12RealiseSol3D

open MathlibExt.Analysis.Scattering.W12RealiseSol3D

/--
info: 'MathlibExt.Analysis.Scattering.W12RealiseSol3D.hasFDerivAt_planeFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_planeFun

/--
info: 'MathlibExt.Analysis.Scattering.W12RealiseSol3D.fderiv_planeFun_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_planeFun_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12RealiseSol3D.coeFn_extOp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_extOp_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12RealiseSol3D.coeFn_extDOp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_extDOp_eq
