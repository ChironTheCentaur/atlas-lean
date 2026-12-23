/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_vgrad_geoX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_vgrad_geoX

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_divV_divH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_divV_divH

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_covX_hgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_covX_hgrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_conformalSpray_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_conformalSpray_pushforward

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_xi_vgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_xi_vgrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sum_xi_hgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_xi_hgrad
