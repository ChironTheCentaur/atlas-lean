/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapWire3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapWire3D`

Axiom guards: with every proved piece plugged in, the rigidity rests on `V2Statement` alone and
on the standard axioms.
-/

open MathlibExt.Analysis.Scattering.VecThinCapWire3D

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapWire3D.curvedVectorRigidity_of_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedVectorRigidity_of_v2
/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapWire3D.normL_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms normL_bound

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapWire3D.curvedVectorRigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedVectorRigidity
