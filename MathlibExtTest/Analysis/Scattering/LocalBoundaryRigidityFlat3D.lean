/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.contDiff_cutGauge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_cutGauge

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.norm_fderiv_cutGauge_sub_id_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_cutGauge_sub_id_le

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.mem_iff_of_injective_of_eq_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_iff_of_injective_of_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.flatGauge_eq_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flatGauge_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.cubeGauge_diffeo' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeGauge_diffeo

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.riemDist_pullback_cubeGauge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_pullback_cubeGauge

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.gauge_confined' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauge_confined

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.gaugedTensor_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensor_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.contDiff_gaugedTensor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_gaugedTensor

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.gaugedTensor_cubeGauge_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensor_cubeGauge_eq

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D.local_boundary_rigidity_flat_cube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_flat_cube
