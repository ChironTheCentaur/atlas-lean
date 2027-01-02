/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttDefs3D`

The identity weight is a shell weight, and at zero attenuation the attenuated statement gives
#1624's `A7`. Axiom guards.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

example : IsShellWeight (fun _ _ => ContinuousLinearMap.id ℝ (Vec 3)) 1 2 := isShellWeight_id 3 1 2

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttDefs3D.attA7_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms attA7_zero
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttDefs3D.attShellXRayVanishes_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attShellXRayVanishes_zero_iff
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttDefs3D.isShellWeight_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isShellWeight_id
