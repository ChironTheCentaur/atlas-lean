/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDistanceFlat3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.riemDist_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemDist_flat

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricChordsMinimize_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricChordsMinimize_flat

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hasBoundaryFirstVariation_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasBoundaryFirstVariation_flat

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.boundaryDist_hypotheses_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryDist_hypotheses_flat
