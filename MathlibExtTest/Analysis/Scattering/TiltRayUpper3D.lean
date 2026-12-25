/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TiltRayUpper3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.TiltRayUpper3D

/--
info: 'MathlibExt.Analysis.Scattering.TiltRayUpper3D.exists_nonTrapping_tilt_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonTrapping_tilt_ball

/--
info: 'MathlibExt.Analysis.Scattering.TiltRayUpper3D.radialCorrectorBound_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCorrectorBound_tilt

/--
info: 'MathlibExt.Analysis.Scattering.TiltRayUpper3D.hback_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hback_tilt

/--
info: 'MathlibExt.Analysis.Scattering.TiltRayUpper3D.rayTensor_le_tilt_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_tilt_add

/--
info: 'MathlibExt.Analysis.Scattering.TiltRayUpper3D.rayTensor_le_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_tilt
