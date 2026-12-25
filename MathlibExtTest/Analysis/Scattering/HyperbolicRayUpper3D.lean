/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D.exists_nonTrapping_hyp_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonTrapping_hyp_ball

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D.radialCorrectorBound_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCorrectorBound_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D.hback_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hback_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D.rayTensor_le_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_hyp
