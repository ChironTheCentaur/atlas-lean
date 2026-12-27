/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitSampleComplexity

/-!
# Axiom and regression checks for `ExplicitSampleComplexity` (AH3)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ExplicitSampleComplexity

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.length_elemCodeList2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms length_elemCodeList2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.integral_norm_sq_elemFiniteRecon2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_elemFiniteRecon2D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.integral_norm_sq_elemFiniteRecon2DArcs_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_elemFiniteRecon2DArcs_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.card_monoIdx_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_monoIdx_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.card_capParams_samples_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_capParams_samples_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.card_capParams_net_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_capParams_net_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.norm_cgoPlaneWaveL2_negFaceVec_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_negFaceVec_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.norm_pairB_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pairB_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.norm_dataReconChoiceFree_sub_fourier_le_explicitGrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconChoiceFree_sub_fourier_le_explicitGrid

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitSampleComplexity.explicit_sample_complexity_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicit_sample_complexity_closed_form_capstone
