/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D.eventually_norm_iteratedFDeriv_param_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_norm_iteratedFDeriv_param_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D.flat_cube_rigidity_witness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_cube_rigidity_witness

/--
info: 'MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D.local_boundary_rigidity_flat_cube_final_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_flat_cube_final_nonvacuous
