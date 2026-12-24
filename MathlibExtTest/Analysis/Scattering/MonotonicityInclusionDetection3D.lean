/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D

open MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.isMeasurableAnisoElliptic_testCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMeasurableAnisoElliptic_testCond

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.monotonicity_test_passes_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_test_passes_of_subset

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.isoMat3_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isoMat3_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.monotonicity_test_fails_of_halfspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_test_fails_of_halfspace

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.monotonicity_test_null_outside_halfspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_test_null_outside_halfspace

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.monotonicity_shape_convex_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_shape_convex_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.inner_single_zero_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_single_zero_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D.monotonicity_ball_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_ball_witness
