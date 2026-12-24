/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDistance3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.openFace_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openFace_unique

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.eq_of_tangential_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_tangential_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.riemCurveLen_metricChord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemCurveLen_metricChord

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricTravelTime_eq_riemDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricTravelTime_eq_riemDist

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.unitTravelTime_eq_of_boundaryDist_eq_tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitTravelTime_eq_of_boundaryDist_eq_tangential

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.unitTravelTime_eq_of_boundaryDist_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitTravelTime_eq_of_boundaryDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_eq_of_boundaryDist_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_boundaryDist_eq
