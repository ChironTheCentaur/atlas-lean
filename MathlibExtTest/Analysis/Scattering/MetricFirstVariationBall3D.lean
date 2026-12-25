/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.riemDist_eq_metricPolarCalib_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_eq_metricPolarCalib_ball

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.inner_endCovector_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_endCovector_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasSphereFirstVariation_of_simple' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasSphereFirstVariation_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.eq_of_tangential_eq_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_tangential_eq_sphere

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.endCovector_eq_of_boundaryDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endCovector_eq_of_boundaryDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_eq_of_boundaryDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_eq_of_boundaryDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricBallConvex_of_eqOn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricBallConvex_of_eqOn
