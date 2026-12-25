/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.flat_flow_eq_line' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_flow_eq_line

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.flat_flow_far' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_flow_far

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.exists_cube_exit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_cube_exit

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.exists_flat_chord' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_flat_chord

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.rayLowerBoundFlatCube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayLowerBoundFlatCube

/--
info: 'MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D.flat_cube_chord_ext' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_cube_chord_ext
