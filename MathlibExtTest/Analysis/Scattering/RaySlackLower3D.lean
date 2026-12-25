/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RaySlackLower3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RaySlackLower3D

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackLower3D.rayTensor_ge_of_length' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_ge_of_length

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackLower3D.length_comparison_of_riemDist_le_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_comparison_of_riemDist_le_add

/--
info: 'MathlibExt.Analysis.Scattering.RaySlackLower3D.rayTensor_ge_of_riemDist_le_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_ge_of_riemDist_le_add
