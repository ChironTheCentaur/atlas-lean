/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricPolarJoint3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiffAt_metricPolarCalib_joint' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_metricPolarCalib_joint

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiffOn_metricPolarCalib_joint' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_metricPolarCalib_joint

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.abs_taylor2_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_taylor2_le

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_taylor2_sphereCurve' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_taylor2_sphereCurve

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_riemDist_taylor2_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_riemDist_taylor2_sphere
