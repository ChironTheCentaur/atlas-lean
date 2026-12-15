/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

/-!
# Axiom-Hygiene Tests for `AdaptiveLepskiiParameterSelectionND` (Track A Step 22)

Verifies that all core theorems of the regularity-blind (unknown-`α`, unknown-`S_H`) dyadic Lepskii
balancing reconstructor, simultaneous oracle Mandache optimality, polylogarithmic dyadic sample
complexity, and end-to-end coupling to Step 21's 100% finite-dimensional Galerkin Stage-2 solver
(`∀ d ≥ 3`) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.lepskii_oracle_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lepskii_oracle_bound

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.norm_fullyDiscreteSynthL2ND_cube_general_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fullyDiscreteSynthL2ND_cube_general_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.adaptiveLepskii_total_samples_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adaptiveLepskii_total_samples_le

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.adaptiveCandidateReconND_error_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adaptiveCandidateReconND_error_decomposition

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.adaptiveLepskiiClosedFormReconND_oracle_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adaptiveLepskiiClosedFormReconND_oracle_rate

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.adaptiveLepskiiClosedFormReconND_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adaptiveLepskiiClosedFormReconND_tendsto_zero

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND

/-- info: 'MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND.twoStage_adaptiveLepskii_optimal_linear_floor_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_adaptiveLepskii_optimal_linear_floor_ND

end MathlibExtTest.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
