/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

/-!
# Axiom-Hygiene Tests for `TwoStageGlobalToGaussNewtonReconND` (Track A Step 17)

Verifies that all core theorems of the end-to-end two-stage finite-sample 2D DFT real-sphere →
Banach Gauss–Newton nonlinear diffraction tomography reconstruction pipeline (`∀ d ≥ 3`) depend
solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.half_pow_mul_le_of_ceil_log2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms half_pow_mul_le_of_ceil_log2

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.exists_gaussNewton_warmStart_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_gaussNewton_warmStart_refinement

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.twoStageWarmStartThresholdND_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStageWarmStartThresholdND_pos

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.dftReconLogConstND_mul_rpow_le_half_Rb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dftReconLogConstND_mul_rpow_le_half_Rb

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.twoStage_dft_to_gaussNewton_endToEnd_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_dft_to_gaussNewton_endToEnd_ND

/-- info: 'MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND.twoStage_global_nonlinear_diffraction_tomography_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_global_nonlinear_diffraction_tomography_capstone_ND

end MathlibExtTest.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
