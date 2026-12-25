/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncAnalytic3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncAnalytic3D

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_bilin' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_bilin

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_metricHam' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricHam

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_hamField' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_hamField

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_hamCutoffField' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_hamCutoffField

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_metricFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricFlow

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_bncNorm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_bncNorm

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_bncDatum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_bncDatum

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_bncMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_bncMap

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_unc2_chartTan' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_unc2_chartTan

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.pb_eq_near_of_analyticMetric_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pb_eq_near_of_analyticMetric_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_of_comp_eq_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_of_comp_eq_id

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.pb_eq_near_of_analyticMetrics_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pb_eq_near_of_analyticMetrics_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BncAnalytic3D.analyticAt_metricFlow_of_trajectory' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_metricFlow_of_trajectory
