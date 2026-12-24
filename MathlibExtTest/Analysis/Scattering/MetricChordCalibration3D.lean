/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordCalibration3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.sub_le_riemCurveLen_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_le_riemCurveLen_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.abs_sub_le_integral_riemSpeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sub_le_integral_riemSpeed

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.inner_le_riemSpeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_le_riemSpeed

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib_hasFDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPolarCalib_hasFDeriv

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib_contDiffAt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPolarCalib_contDiffAt_le

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.exists_metricCalibration_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_metricCalibration_of_simple

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib_sub_le_riemCurveLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPolarCalib_sub_le_riemCurveLen

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.tendsto_metricPolarCalib_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_metricPolarCalib_pole

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib_le_riemCurveLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricPolarCalib_le_riemCurveLen

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricChordsMinimize_of_isMetricSimpleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricChordsMinimize_of_isMetricSimpleOn
