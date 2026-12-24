/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSmallBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.eventually_isMetricSimpleOn_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_isMetricSimpleOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricPolarConvexOn_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricPolarConvexOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricNonTrappingOn_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricNonTrappingOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricNorm_lt_of_polarDomain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricNorm_lt_of_polarDomain

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.lt_exitTime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_exitTime

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.mem_ball_of_ends' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_ball_of_ends

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_smallBall_constants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_smallBall_constants

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp_eventuallyEq_lowExp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricExp_eventuallyEq_lowExp
