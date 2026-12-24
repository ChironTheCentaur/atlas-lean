/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.isCompact_bandOver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_bandOver

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_nonTrappingOn_of_strictlyConvexOver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonTrappingOn_of_strictlyConvexOver

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_eq_symDeriv_of_xray_tensor_strictlyConvex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_xray_tensor_strictlyConvex

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.strictlyConvexOver_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictlyConvexOver_flat

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.strictlyConvexOver_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictlyConvexOver_tilt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_uniformExit_of_strictlyConvexOver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniformExit_of_strictlyConvexOver

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.eq_zero_of_le_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_le_abs

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.xRayVanishes_of_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xRayVanishes_of_line

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_eq_symDeriv_of_xray_tensor_strictlyConvex_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_xray_tensor_strictlyConvex_eventually
