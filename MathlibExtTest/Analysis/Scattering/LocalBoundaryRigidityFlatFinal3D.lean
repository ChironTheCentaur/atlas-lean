/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D.gaugeSmallnessFlatCube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeSmallnessFlatCube

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D.local_boundary_rigidity_flat_cube_final' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_flat_cube_final
