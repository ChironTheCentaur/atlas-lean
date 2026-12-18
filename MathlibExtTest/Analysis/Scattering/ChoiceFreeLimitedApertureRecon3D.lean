/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.rateCc_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.rateCc_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.contConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.contConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContArcErr_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContArcErr_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContinueRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContinueRate_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capContinueRate_nhdsGT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capContinueRate_nhdsGT

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.measurable_uncurry_capContinue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.measurable_uncurry_capContinue

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContinue_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capContinue_congr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capSched_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capSched_pos

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_sched_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_sched_admissible

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_ptErr_sched_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_ptErr_sched_lt

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capDataReconChoiceFree_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capDataReconChoiceFree_congr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.exists_norm_capDataReconChoiceFree_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.exists_norm_capDataReconChoiceFree_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capDataReconChoiceFree_sub_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capDataReconChoiceFree_sub_fourier

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.pointEst_capContinue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.pointEst_capContinue

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.exists_norm_capSpatialReconChoiceFree_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.exists_norm_capSpatialReconChoiceFree_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_norm_capSpatialReconChoiceFree_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.eventually_norm_capSpatialReconChoiceFree_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capSpatialReconChoiceFree_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_capSpatialReconChoiceFree_sub

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_eLpNorm_capSpatialReconChoiceFree_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.tendsto_eLpNorm_capSpatialReconChoiceFree_sub

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone

end MathlibExtTest.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D
