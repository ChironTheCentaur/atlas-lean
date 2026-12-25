/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearTiltSimple3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NearTiltSimple3D

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.contDiff_tiltProfile' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_tiltProfile

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.heightCometric_tiltProfile' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heightCometric_tiltProfile

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.tilt_cometric_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilt_cometric_eq

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.fderiv_fderiv_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.curvForm_tilt_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_tilt_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.abs_tilt_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_tilt_le

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.exp_tilt_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_tilt_bounds

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.tilt_rad_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilt_rad_pos

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricTouchFree_tilt_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricTouchFree_tilt_ball

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricTouchFree_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricTouchFree_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricPolarConvexOn_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricPolarConvexOn_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.unit_bounds_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unit_bounds_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricNonTrappingOn_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricNonTrappingOn_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.a_le_sixth' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms a_le_sixth

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.simpleBallHyps_of_noConjugatePoints_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleBallHyps_of_noConjugatePoints_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.metricJacobi_tilt_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricJacobi_tilt_lower

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.eq_zero_of_metricJacobi_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_metricJacobi_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.metricNoConjugatePointsOn_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNoConjugatePointsOn_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.noConjugateNearTilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms noConjugateNearTilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.simpleBallHyps_near_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleBallHyps_near_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.simpleBallHyps_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleBallHyps_tilt

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricSimpleOn_tilt_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricSimpleOn_tilt_ball

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.isMetricBallConvex_tilt_of_eqOn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricBallConvex_tilt_of_eqOn

/--
info: 'MathlibExt.Analysis.Scattering.NearTiltSimple3D.gaugeMap_eq_self_tilt_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_eq_self_tilt_ball
