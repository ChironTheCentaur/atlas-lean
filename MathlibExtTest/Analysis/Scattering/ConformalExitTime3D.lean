/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalExitTime3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGeodesicFlow_flip

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.exitTime_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitTime_mem

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.exitTime_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitTime_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.exitTime_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitTime_pos

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.mem_openCube_of_lt_exitTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_openCube_of_lt_exitTime

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.exitTime_mem_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitTime_mem_frontier

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.isNonTrapping_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonTrapping_flat
