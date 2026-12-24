/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_solenoidal_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_solenoidal_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_eq_symDeriv_of_rayTensor_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_rayTensor_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_flat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_tilt
