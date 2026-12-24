/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D.one_le_of_logConvex_sixteen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_of_logConvex_sixteen

/--
info: 'MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D.exists_ray_energy_cubic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ray_energy_cubic

/--
info: 'MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D.exists_gauge_rigidity_of_ray_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_of_ray_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_nonneg_of_riemDist_le
