/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

open MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.norm_planeWaveFun_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveFun_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.norm_planeWaveL2_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveL2_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.continuous_planeWaveL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeWaveL2

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.continuous_uncurry_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_uncurry_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.measurable_uncurry_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_uncurry_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.fitSelect_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fitSelect_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.capFit_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capFit_congr

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.capFit_spec_of_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capFit_spec_of_fit

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.norm_capData_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capData_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyCapRecon_congr

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyCapRecon_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.capDataThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capDataThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.capLevel_le_of_le_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capLevel_le_of_le_threshold

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.le_choiceT_of_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_choiceT_of_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.capThresholds_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capThresholds_of_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.tendsto_capLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_capLevel

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.tendsto_capOmega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_capOmega

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D.noisyCapRecon_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyCapRecon_capstone

end MathlibExtTest.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D
