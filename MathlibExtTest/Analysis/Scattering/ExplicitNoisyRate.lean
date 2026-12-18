/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ExplicitNoisyRate

/-!
# Explicit constant in the noisy inverse Born rate: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.ExplicitNoisyRate` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ExplicitNoisyRate

open MathlibExt.Analysis.Scattering.ExplicitNoisyRate

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.sRad_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sRad_eq

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.sRad_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sRad_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.sRad_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sRad_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.sharpContrastRadius_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sharpContrastRadius_eq

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.sharpDataRadius_le_sharpContrastRadius'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sharpDataRadius_le_sharpContrastRadius'

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.mul_sharpDataRadius_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_sharpDataRadius_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.mul_div_one_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_div_one_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.majorant_root_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms majorant_root_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.lipschitz_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitz_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.invBorn_majorant_of_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBorn_majorant_of_root

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.norm_invBornPartialSum_sub_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_invBornPartialSum_sub_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.explicitNoiseLevel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitNoiseLevel_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.explicitNoiseLevel_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitNoiseLevel_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.explicitRateConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitRateConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.invBornPartialSum_explicit_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invBornPartialSum_explicit_rate

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.restrict_explicit_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restrict_explicit_rate

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.multiAngle_helmholtz3D_explicit_rate_of_visibleOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_explicit_rate_of_visibleOn

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.voxelClass_explicit_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms voxelClass_explicit_rate

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyRate.hatClass_explicit_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hatClass_explicit_rate

end MathlibExtTest.Analysis.Scattering.ExplicitNoisyRate
