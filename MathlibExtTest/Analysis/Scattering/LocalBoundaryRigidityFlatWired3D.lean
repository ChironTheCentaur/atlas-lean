/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D.rayUpperBoundFlatCube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayUpperBoundFlatCube

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D.local_boundary_rigidity_flat_cube_of_small' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_flat_cube_of_small
