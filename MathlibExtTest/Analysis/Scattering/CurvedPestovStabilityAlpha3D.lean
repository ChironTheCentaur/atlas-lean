/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityAlpha3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_alpha

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_cap

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_cap_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_cap_ball

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_cap_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_cap_witness

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_eq_symDeriv_of_rayTensor_eq_zero_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_rayTensor_eq_zero_cap
