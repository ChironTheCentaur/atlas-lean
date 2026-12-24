/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WedgeLiftOdd3D

open MathlibExt.Analysis.Scattering.WedgeLiftOdd3D

/--
info: 'MathlibExt.Analysis.Scattering.WedgeLiftOdd3D.isBounded_doubledBoxDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBounded_doubledBoxDom

/--
info: 'MathlibExt.Analysis.Scattering.WedgeLiftOdd3D.outerOddData_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerOddData_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.WedgeLiftOdd3D.outerOddTest_vanishesNear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerOddTest_vanishesNear

/--
info: 'MathlibExt.Analysis.Scattering.WedgeLiftOdd3D.wedgeLiftStepOdd_of_pairingIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedgeLiftStepOdd_of_pairingIdentity

/--
info: 'MathlibExt.Analysis.Scattering.WedgeLiftOdd3D.tiny_patch_wedge_calderon_3D_oddCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tiny_patch_wedge_calderon_3D_oddCore
