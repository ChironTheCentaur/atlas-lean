/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricCrokeVolume3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricFlow_smul

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isNonTrappingBandMetric_of_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonTrappingBandMetric_of_unit

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.travelTimeH_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms travelTimeH_pos

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricTravelTime_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricTravelTime_smul

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_eq_of_unitTravelTime_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_unitTravelTime_eq
