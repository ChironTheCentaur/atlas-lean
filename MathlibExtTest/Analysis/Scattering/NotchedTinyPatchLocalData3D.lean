/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D

/--
info: 'MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D.localPairing_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localPairing_eq

/--
info: 'MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D.localPairing_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localPairing_symm

/--
info: 'MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D.localData_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localData_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D.isBounded_notchedCubeDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBounded_notchedCubeDom
