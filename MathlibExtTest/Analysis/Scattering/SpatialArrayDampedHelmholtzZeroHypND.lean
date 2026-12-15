/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND

/-!
# Tests for `MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND`
-/

open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.distortedBornDeriv_pushForward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distortedBornDeriv_pushForward

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.norm_spatialArrayLepskiiSensorSynthND_sub_maskedSource_3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialArrayLepskiiSensorSynthND_sub_maskedSource_3D_le

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.multiDetector_yukawa3D_spatialArray_oracleFree_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiDetector_yukawa3D_spatialArray_oracleFree_beyondBorn_continuation

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.multiDetector_dampedHelmholtz3D_spatialArray_oracleFree_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiDetector_dampedHelmholtz3D_spatialArray_oracleFree_continuation

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.exists_fup_closedBall_twoViewBlindCone_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fup_closedBall_twoViewBlindCone_contraction

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.exists_zeroHyp_twoViewBlindCone_spatialArray_yukawa3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_twoViewBlindCone_spatialArray_yukawa3D_witness

/--
info: 'MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND.exists_zeroHyp_twoViewBlindCone_spatialArray_dampedHelmholtz3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_twoViewBlindCone_spatialArray_dampedHelmholtz3D_witness
