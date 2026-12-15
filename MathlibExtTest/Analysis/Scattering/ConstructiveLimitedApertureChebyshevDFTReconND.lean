/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

/-!
# Axiom-Hygiene Tests for `ConstructiveLimitedApertureChebyshevDFTReconND` (Track A Step 19)

Verifies that all core theorems of the constructive finite-sample 2D Chebyshev–DFT limited-aperture
patch reconstruction operator and end-to-end limited-aperture two-stage Banach Gauss–Newton solver
(`∀ d ≥ 3`) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.cos_complexArccos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cos_complexArccos

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.abs_im_complexArccos_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_im_complexArccos_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.norm_chebDFTExtrap2D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_chebDFTExtrap2D_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.patchChebDFT_angular_sample_complexity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms patchChebDFT_angular_sample_complexity_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.norm_patchChebDFTFourierEstND_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_patchChebDFTFourierEstND_sub_fourier_le

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.patchChebDFTClosedFormReconND_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms patchChebDFTClosedFormReconND_log_rate

/-- info: 'MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND.twoStage_limitedAperture_patch_to_gaussNewton_endToEnd_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_limitedAperture_patch_to_gaussNewton_endToEnd_ND

end MathlibExtTest.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
