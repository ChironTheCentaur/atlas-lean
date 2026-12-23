/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeIdentity3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.comm_lapV_geoX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comm_lapV_geoX

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_const_nsq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_const_nsq_mul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.divV_vgrad_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divV_vgrad_add

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.weighted_vflux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_vflux

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_vflux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_vflux

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_mode_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mode_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.divV_hgrad_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divV_hgrad_mode

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.pestov_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_mode
