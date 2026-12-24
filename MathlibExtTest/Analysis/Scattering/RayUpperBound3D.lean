/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayUpperBound3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.RayUpperBound3D

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.real_quad_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_quad_le

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.sq_le_of_corrector' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_le_of_corrector

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.sub_le_mul_riemDist' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_le_mul_riemDist

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.fderiv_polarCalib_radial' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_polarCalib_radial

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.fderiv_radialCorrector_radial' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_radialCorrector_radial

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.rayTensor_le_of_riemDist_le_ext' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_of_riemDist_le_ext

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.rayTensor_le_of_riemDist_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_le_of_riemDist_le

/--
info: 'MathlibExt.Analysis.Scattering.RayUpperBound3D.exists_gauge_rigidity_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_of_riemDist_eq
