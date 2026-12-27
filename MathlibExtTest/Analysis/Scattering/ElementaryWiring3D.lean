/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryWiring3D

/-!
# Elementary 3D closed-form wiring: axiom hygiene tests
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ElementaryWiring3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemValueIntegral3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemValueIntegral3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemGradientIntegral3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemGradientIntegral3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.valueIntegral_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valueIntegral_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.gradientIntegral_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gradientIntegral_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemDualShellP3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemDualShellP3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemDualShellQ3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemDualShellQ3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.dualShellP_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualShellP_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.dualShellQ_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualShellQ_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.stepConst_le_elemStepConst3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepConst_le_elemStepConst3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemNoiseThreshold3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemNoiseThreshold3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.classMassBar_mono_Λ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms classMassBar_mono_Λ

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.stepBar₁_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBar₁_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.stepBar₂_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBar₂_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.logThreshold_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logThreshold_mono

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemNoiseThreshold3D_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemNoiseThreshold3D_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_rate_of_noisy_farField_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.noisyPlaneWaveStabilityRateElem3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms noisyPlaneWaveStabilityRateElem3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapExponent3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapExponent3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapExponent3D_le_capExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapExponent3D_le_capExponent

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapsExp3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapsExp3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapsExp3D_le_capsExp3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapsExp3D_le_capsExp3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapsExp3D_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapsExp3D_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.totalOpBound_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms totalOpBound_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemTotalOpBound3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemTotalOpBound3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.farFieldFunctionalBound_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms farFieldFunctionalBound_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.one_le_elemCapConst3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_elemCapConst3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapConst3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapConst3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.capConst_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capConst_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.capRate_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capRate_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapRate3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapRate3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapNoiseThreshold3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapNoiseThreshold3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapRate3D_lt_elemNoiseThreshold3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapRate3D_lt_elemNoiseThreshold3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_farFieldData_sub_le_elemCapRate

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_sub_le_rate_of_caps_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_rate_of_caps_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemFullNoiseLevel3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemFullNoiseLevel3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemFullNoiseLevel3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemFullNoiseLevel3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapsNoiseLevel3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapsNoiseLevel3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_sub_le_log_full3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_log_full3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_weighted_fourier_sub_le_full3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sobolevLogStabilityBound_full3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_sub_le_log_caps3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_log_caps3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_weighted_fourier_sub_le_caps3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sobolevLogStabilityBound_caps3D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.coeffBound_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coeffBound_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCoeffBound3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCoeffBound3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.taylorTail_schedDeg_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taylorTail_schedDeg_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.approxErr_schedDeg_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms approxErr_schedDeg_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.contConst_rateCc_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contConst_rateCc_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.capContArcErr_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capContArcErr_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.capContinueRate_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capContinueRate_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_capContinueChoiceFree_sub_le_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.tendsto_elemCapContArcErr3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_elemCapContArcErr3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.tendsto_elemCapContinueRate3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_elemCapContinueRate3D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapDataThreshold3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapDataThreshold3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.elemCapDataThreshold3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms elemCapDataThreshold3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_noisyCapRecon_sub_fourier_le_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_diffraction_tomography_3D_closed_form
