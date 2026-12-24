/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRaySmall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedRaySmall3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.sqrt_det_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_det_ge

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.integral_trace_le_of_volume' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_trace_le_of_volume

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.rayTensor_nonneg_of_length' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_nonneg_of_length

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.exists_comp_taylor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_comp_taylor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.exists_fderiv_ray_sq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fderiv_ray_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.exists_ray_energy_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ray_energy_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.exists_gauge_cubic_bound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_cubic_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRaySmall3D.exists_gauge_cubic_bound_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_cubic_bound_tilt
