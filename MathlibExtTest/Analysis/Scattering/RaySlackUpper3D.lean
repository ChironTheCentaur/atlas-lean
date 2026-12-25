/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RaySlackUpper3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RaySlackUpper3D

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackUpper3D.rayTensor_le_of_riemDist_le_ext_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_of_riemDist_le_ext_add

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackUpper3D.rayTensor_le_of_riemDist_le_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_of_riemDist_le_add

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackUpper3D.rayTensor_le_hyp_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_hyp_add
