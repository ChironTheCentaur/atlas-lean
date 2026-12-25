/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatSimple3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NearFlatSimple3D

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.metricFlow_straight' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_straight

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.cubeConvex_closed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeConvex_closed

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.cubeConvex_inflow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeConvex_inflow

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.isMetricCubeConvex_of_eq_id_off' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricCubeConvex_of_eq_id_off

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.isMetricPolarConvexOn_openCube_of_eq_id_off' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricPolarConvexOn_openCube_of_eq_id_off

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.inner_posGrad_metricHam' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_posGrad_metricHam

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.time_le_of_forall_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms time_le_of_forall_mem

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.isNonTrappingBandMetric_of_near_flat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isNonTrappingBandMetric_of_near_flat

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimple3D.isMetricNonTrappingOn_openCube_of_near_flat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricNonTrappingOn_openCube_of_near_flat
