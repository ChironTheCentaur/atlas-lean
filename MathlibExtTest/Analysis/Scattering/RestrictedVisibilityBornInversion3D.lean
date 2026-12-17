/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D

/-!
# Born branch repaired for bounded apertures: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RestrictedVisibilityBornInversion3D

open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.injective_of_bounded_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_of_bounded_below

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.isClosed_range_of_bounded_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_range_of_bounded_below

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.exists_leftInverse_of_bounded_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_leftInverse_of_bounded_below

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.boundedBelowLeftInverse_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedBelowLeftInverse_apply

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_boundedBelowLeftInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_boundedBelowLeftInverse_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_bornFieldTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_bornFieldTerm

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_totalField

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_restrict_G_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_restrict_G_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_restrict_M_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_restrict_M_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_inverseBornSeries_recovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_inverseBornSeries_recovers

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.restrict_noisy_optimal_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_noisy_optimal_rate

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_map_forwardMap_sub_firstBorn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_map_forwardMap_sub_firstBorn_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.observedOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms observedOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.VisibleOn.observedOp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VisibleOn.observedOp_bound

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.visibleLeftInverse_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleLeftInverse_masked

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_visibleLeftInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_visibleLeftInverse_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.visibleOn_supportedL2_of_fup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleOn_supportedL2_of_fup

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.VisibleOn.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VisibleOn.mono

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.VisibleOn.anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VisibleOn.anti

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.VisibleOn.le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VisibleOn.le_one

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.coe_modelInclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_modelInclusion

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_modelInclusion_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_modelInclusion_le

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.visibleHelmholtz3DSystem_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleHelmholtz3DSystem_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.visibleLeftInverse_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms visibleLeftInverse_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.multiAngle_helmholtz3D_closedForm_of_visibleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_closedForm_of_visibleOn

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn

/--
info: 'MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D.norm_spectralFusion_forwardMap_sub_observed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralFusion_forwardMap_sub_observed_le

end MathlibExtTest.Analysis.Scattering.RestrictedVisibilityBornInversion3D
