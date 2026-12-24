/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.flatQuad_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flatQuad_smul

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.hasFDerivAt_flatH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_flatH

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.hasFDerivAt_flatCorr' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_flatCorr

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.flat_invFunOn_expPolar' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_invFunOn_expPolar

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.flat_radialCorrector_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_radialCorrector_eq

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.radialCorrectorBound_flat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCorrectorBound_flat

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.radialCorrectorBound_flat_infDist' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCorrectorBound_flat_infDist

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.radialCorrectorBound_flat_cube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radialCorrectorBound_flat_cube

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.isSimpleOn_flat_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSimpleOn_flat_ball

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D.rayTensor_le_of_riemDist_le_flat_cube' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_of_riemDist_le_flat_cube
