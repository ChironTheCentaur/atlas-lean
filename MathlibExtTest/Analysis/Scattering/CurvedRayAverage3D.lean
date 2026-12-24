/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRayAverage3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedRayAverage3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayAverage3D.measurePreserving_flow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_flow

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayAverage3D.exists_visitTime_lower_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_visitTime_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayAverage3D.integral_tensorDatum_flow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_tensorDatum_flow

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayAverage3D.integral_sphere_quad' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sphere_quad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayAverage3D.exists_ray_average_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ray_average_bound
