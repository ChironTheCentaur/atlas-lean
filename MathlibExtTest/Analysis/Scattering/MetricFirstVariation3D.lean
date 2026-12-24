/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricCubeConvex_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMetricCubeConvex_conformal

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricCubeConvex_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMetricCubeConvex_flat

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isMetricCubeConvex_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMetricCubeConvex_bowl

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_reverse

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricExp_reverse

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasFDerivAt_metricPolarCalib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_metricPolarCalib

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.riemDist_le_metricPolarCalib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_le_metricPolarCalib

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib_le_riemDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPolarCalib_le_riemDist

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.riemDist_eq_metricPolarCalib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_eq_metricPolarCalib

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exitCovector_mem_polarDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitCovector_mem_polarDomain

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exit_partials_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exit_partials_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.partials_exit_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partials_exit_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasBoundaryFirstVariation_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasBoundaryFirstVariation_of_simple
