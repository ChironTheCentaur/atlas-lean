/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D

/-!
# Axiom-Hygiene Tests for `EwaldSphereCoverageGeometry3D`

Verifies that every theorem of the Ewald-sphere coverage geometry module
(Track Y, rung Y1) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.EwaldSphereCoverageGeometry3D

open MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.norm_add_smul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add_smul_sq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.mem_ewaldSphere3D_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_ewaldSphere3D_iff

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.mem_ewaldSphere3D_iff_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_ewaldSphere3D_iff_exists

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldSphere3D_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldSphere3D_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldCoverage3D_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage3D_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.zero_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldCoverage3D_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage3D_sphere

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.exists_unit_orthogonal_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal_pair

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.smul_axis_not_mem_ewaldSphere3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_axis_not_mem_ewaldSphere3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.smul_axis_not_mem_ewaldCoverage3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_axis_not_mem_ewaldCoverage3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.norm_sub_inner_smul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_inner_smul_sq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldCoverage3D_tiltDirections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage3D_tiltDirections

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.norm_sq_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_three

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.inner_single_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_single_one

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.norm_single_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_single_one

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.equatorialDirections_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equatorialDirections_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.xAxisDirections_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xAxisDirections_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.equatorial_axis_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equatorial_axis_obstruction

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldCoverage3D_equatorial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage3D_equatorial

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.ewaldCoverage3D_xAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage3D_xAxis

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisCoverage3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisCoverage3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisCoverage3D_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisCoverage3D_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.diagonal_not_mem_twoAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_not_mem_twoAxis

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisWitness_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisWitness_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisWitness_not_mem_twoAxisCoverage3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisWitness_not_mem_twoAxisCoverage3D

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisCoverage3D_ne_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisCoverage3D_ne_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisCoverage3D_ssubset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisCoverage3D_ssubset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.EwaldSphereCoverageGeometry3D.twoAxisCoverage3D_ssubset_ewaldCoverage3D_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoAxisCoverage3D_ssubset_ewaldCoverage3D_sphere

end MathlibExtTest.Analysis.Scattering.EwaldSphereCoverageGeometry3D
