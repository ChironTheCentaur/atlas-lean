/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensDefectTilt3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LensDefectTilt3D

/--
info: 'MathlibExt.Analysis.Scattering.LensDefectTilt3D.exists_norm_gaugeMap_sub_le_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_gaugeMap_sub_le_tilt

/--
info: 'MathlibExt.Analysis.Scattering.LensDefectTilt3D.expConformalMetric_mulVec_heightCometric_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expConformalMetric_mulVec_heightCometric_tilt

/--
info: 'MathlibExt.Analysis.Scattering.LensDefectTilt3D.matrix_eq_exp_of_mulVec_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrix_eq_exp_of_mulVec_tilt

/--
info: 'MathlibExt.Analysis.Scattering.LensDefectTilt3D.abs_riemDist_outer_sub_le_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_riemDist_outer_sub_le_tilt

/--
info: 'MathlibExt.Analysis.Scattering.LensDefectTilt3D.distanceDefectTilt_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distanceDefectTilt_tilt
