/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExpAnalytic3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricExpAnalytic3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_lowHam' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_lowHam

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_lowCutoffField' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_lowCutoffField

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.continuous_lowFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_lowFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_lowFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_lowFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_lowFlow_of_trajectory' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_lowFlow_of_trajectory

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_metricExp_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricExp_zero

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_inner_cometric' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_inner_cometric

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_metricNorm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricNorm

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_metricDir' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricDir

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticAt_metricExp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricExp

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.metricFlow_mem_of_mem_polarDomain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_mem_of_mem_polarDomain

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticOnNhd_metricExp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_metricExp

/--
info: 'MathlibExt.Analysis.Scattering.MetricExpAnalytic3D.analyticOnNhd_metricExp_symm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_metricExp_symm

/-- Non-vacuity: for the flat cometric every hypothesis of `analyticOnNhd_metricExp` holds on the
unit ball, so `exp_0` is analytic on its whole domain there. -/
example : AnalyticOnNhd ℝ (metricExp (isCometric_flat 3) one_pos 0)
    (metricExpDomain (isCometric_flat 3) one_pos 0 (Metric.ball 0 1)) :=
  analyticOnNhd_metricExp (isCometric_flat 3) one_pos Metric.isOpen_ball Metric.ball_subset_closedBall
    analyticOnNhd_const (Metric.mem_ball_self one_pos)
